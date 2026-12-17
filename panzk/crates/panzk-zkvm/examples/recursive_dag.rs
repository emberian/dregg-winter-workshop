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

// See docs/notes/cycle-budget.md. This bound covers the payment graph
// below (two non-tip outputs) with the registered 87-draw merged opening.
const CYCLE_FRAME: usize = 334_184;

fn pack_cycle(proof: &[u8]) -> Option<Vec<u8>> {
    if !(16..=CYCLE_FRAME - 8).contains(&proof.len()) || !proof.starts_with(b"SCY1\0\0\0\0") {
        return None;
    }
    let mut frame = vec![0; CYCLE_FRAME];
    frame[..8].copy_from_slice(&(proof.len() as u64).to_le_bytes());
    frame[8..8 + proof.len()].copy_from_slice(proof);
    Some(frame)
}

fn unpack_cycle(frame: &[u8]) -> Option<&[u8]> {
    if frame.len() != CYCLE_FRAME {
        return None;
    }
    let n = usize::try_from(u64::from_le_bytes(frame[..8].try_into().ok()?)).ok()?;
    if !(16..=CYCLE_FRAME - 8).contains(&n) || frame[8 + n..].iter().any(|&x| x != 0) {
        return None;
    }
    let proof = &frame[8..8 + n];
    proof.starts_with(b"SCY1\0\0\0\0").then_some(proof)
}

fn main() {
    let mut args: Vec<_> = env::args().collect();
    let packed = args.get(1).is_some_and(|v| v == "--packed");
    let bridge = args.get(1).is_some_and(|v| v == "--bridge");
    if packed || bridge {
        args.remove(1);
    }
    use dsig_sheetpan::transition::join::prefix::FoldProfile;
    let profile = match args.get(1).map(String::as_str) {
        Some("--rate16") => FoldProfile::Compact,
        Some("--three-stage") => FoldProfile::ThreeStage,
        _ => FoldProfile::Standard,
    };
    if profile != FoldProfile::Standard {
        assert!(bridge, "profile applies to folded joins");
        args.remove(1);
    }
    let width = if args.get(1).is_some_and(|v| v == "--seals") {
        args.remove(1);
        args.remove(1).parse::<usize>().unwrap()
    } else {
        4
    };
    assert!((2..=4).contains(&width));
    let raw_cycle = args.get(1).is_some_and(|s| s == "--raw");
    if raw_cycle {
        args.remove(1);
    }
    let action = args[1].as_str();
    assert!(!raw_cycle || action.starts_with("cycle"));
    let program = SemVmProgram::from_lean_book_bytes(BOOK)
        .unwrap()
        .with_hash_kind(H);
    let both = EndpointIvc::register(&program, &[0, 1], LANES).unwrap();
    if action == "reframe" {
        // Same-key check with independent receiver choice of the envelope.
        let a = request(0, &both, [70, 9, 3, 1]);
        let raw = fs::read(&args[2]).unwrap();
        let legacy = both.frame(&raw).unwrap();
        let tight = EndpointIvc::register(&program, &[0, 1], LANES)
            .unwrap()
            .with_tight_frame()
            .unwrap();
        let frame = tight.frame(both.unframe(&legacy).unwrap()).unwrap();
        for (key, bytes) in [(&both, &legacy), (&tight, &frame)] {
            key.verify(a.initial, LANES as u64, a.final_value, bytes)
                .unwrap();
        }
        assert!(both.unframe(&frame).is_err());
        assert!(tight.unframe(&legacy).is_err());
        assert_eq!(tight.unframe(&frame).unwrap(), raw);
        println!(
            "payment proof={} original={} tight={}",
            raw.len(),
            legacy.len(),
            frame.len()
        );
        return;
    }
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
    let graph = plan(packed, bridge, relations, nodes)
        .unwrap()
        .with_fold_profile(profile);
    let dest = Path::new(&args[3]);
    match action {
        "cycle" | "cycle-check" | "cycle-reject" | "cycle-key" | "cycle-bad-quotient"
        | "cycle-terminal" => {
            assert_eq!(width, 2);
            let start = Instant::now();
            let key = graph.register_cycle().unwrap();
            let setup = start.elapsed();
            if action == "cycle-key" {
                println!(
                    "cycle geometry {:?} links {:?} registered in {setup:?}",
                    key.dimensions(),
                    key.link_dimensions()
                );
                return;
            }
            let count: u32 = args[4].parse().unwrap();
            let wire = fs::read(dest).unwrap();
            // Only begin() reads an SFQ1 input. All other roles require
            // the caller's preselected SCY1 transport, with no fallback.
            let bytes = if raw_cycle || (action == "cycle" && count == 0) {
                wire.as_slice()
            } else {
                unpack_cycle(&wire).expect("noncanonical SCY1 frame")
            };
            let now = Instant::now();
            if matches!(action, "cycle" | "cycle-bad-quotient") {
                let seed = [count as u8 ^ 89; 32];
                let proof = if action == "cycle-bad-quotient" {
                    assert_eq!(count, 1, "only the first step replaces the quotient");
                    key.advance_with_quotient(expected, count - 1, bytes, seed, |_, _, _| Ok(()))
                } else if count == 0 {
                    key.begin(expected, bytes, seed)
                } else {
                    key.advance(expected, count - 1, bytes, seed)
                }
                .unwrap();
                let raw = proof.len();
                let packet = if raw_cycle {
                    proof
                } else {
                    let packet = pack_cycle(&proof).expect("cycle receipt exceeds frame");
                    assert_eq!(unpack_cycle(&packet), Some(proof.as_slice()));
                    packet
                };
                println!(
                    "{action} {count} {raw} raw bytes, {} on wire from {} setup={setup:?} issue={:?} dimensions={:?}",
                    packet.len(),
                    wire.len(),
                    now.elapsed(),
                    key.dimensions()
                );
                fs::write(&args[5], packet).unwrap();
            } else if action == "cycle-terminal" {
                let err = key.verify(expected, count, bytes).unwrap_err();
                assert_eq!(
                    err,
                    dsig_sheetpan::StepError::Verifier("cycle terminal scalar".into())
                );
                println!("refused cycle {count} at terminal scalar only");
            } else if action == "cycle-reject" {
                let err = key.verify(expected, count, bytes).unwrap_err();
                assert!(matches!(err, dsig_sheetpan::StepError::Verifier(_)));
                println!("refused cycle {count} {err:?}");
            } else {
                key.verify(expected, count, bytes).unwrap();
                println!(
                    "accepted cycle {count} setup={setup:?} decision={:?}",
                    now.elapsed()
                );
                if !raw_cycle {
                    assert!(unpack_cycle(&wire[..wire.len() - 1]).is_none());
                    let mut bad = wire.clone();
                    bad.push(0);
                    assert!(unpack_cycle(&bad).is_none());
                    bad.pop();
                    bad[..8].copy_from_slice(&u64::MAX.to_le_bytes());
                    assert!(unpack_cycle(&bad).is_none());
                    // Also exercise padding refusal if an honest packet
                    // happens to fill the frame to the last byte.
                    let mut short = pack_cycle(&bytes[..16]).unwrap();
                    short[CYCLE_FRAME - 1] = 1;
                    assert!(unpack_cycle(&short).is_none());
                }
                assert!(key.verify(expected, count ^ 1, bytes).is_err());
                let mut wrong = expected;
                wrong[3] ^= 1;
                assert!(key.verify(wrong, count, bytes).is_err());
                for off in [0, 8, 16, 16 + (nodes.len() - 1) * 32, bytes.len() - 1] {
                    let mut bad = bytes.to_vec();
                    bad[off] ^= 1;
                    assert!(key.verify(expected, count, &bad).is_err());
                }
                let mut replay = bytes.to_vec();
                replay[8] ^= 1;
                assert!(key.verify(expected, count ^ 1, &replay).is_err());
                assert!(
                    key.verify(expected, count, &bytes[..bytes.len() - 1])
                        .is_err()
                );
            }
        }
        "audit-links" => {
            let depth = args[4].parse::<usize>().unwrap();
            let key = graph.register_layered(depth).unwrap();
            let bytes = fs::read(dest).unwrap();
            println!("registered groups {:?}", key.link_groups().unwrap());
            println!(
                "literal matrix and full public vector agree {:?}",
                key.audit_links(expected, &bytes).unwrap()
            );
        }
        "layer-capacity" => {
            let last = args[3].parse::<usize>().unwrap();
            let key = graph.register_layered(last).unwrap();
            println!("depth {last} has {} public words", key.public_words());
            match graph.register_layered(last + 1) {
                Err(dsig_sheetpan::StepError::BadStatement(
                    "projected statement exceeds arena",
                )) => println!(
                    "next depth refused at registration: projected statement exceeds arena"
                ),
                Err(e) => panic!("unexpected registration failure {e:?}"),
                Ok(_) => panic!("capacity increased; extend the depth sweep"),
            }
        }
        "layer" | "layer-check" | "layer-wiring" | "layer-reject" => {
            let depth = args[4].parse::<usize>().unwrap();
            let start = Instant::now();
            let key = graph.register_layered(depth).unwrap();
            let setup = start.elapsed();
            let bytes = fs::read(dest).unwrap();
            let start = Instant::now();
            match action {
                "layer" => {
                    let result = key.prove(expected, &bytes, [80; 32]).unwrap();
                    println!(
                        "layer {depth} {} bytes from {}, {} coordinates, {} words, setup={setup:?} issue={:?}",
                        result.len(),
                        bytes.len(),
                        key.query_count(),
                        key.public_words(),
                        start.elapsed()
                    );
                    fs::write(&args[5], result).unwrap();
                }
                "layer-check" => {
                    key.verify(expected, &bytes).unwrap();
                    println!(
                        "accepted layer {depth} setup={setup:?} decision={:?}",
                        start.elapsed()
                    );
                    let mut wrong = expected;
                    wrong[0] ^= 1;
                    assert!(key.verify(wrong, &bytes).is_err());
                    let q = 16 + 32 * (nodes.len() - 1);
                    for offset in [0, 8, 16, q, q + key.query_count() * 40 - 1, bytes.len() - 1] {
                        let mut changed = bytes.clone();
                        changed[offset] ^= 1;
                        assert!(key.verify(expected, &changed).is_err());
                    }
                    assert!(key.verify(expected, &bytes[..bytes.len() - 1]).is_err());
                    assert!(
                        graph
                            .register_layered(depth - 1)
                            .unwrap()
                            .verify(expected, &bytes)
                            .is_err()
                    );
                    println!(
                        "wrong depth, endpoint, seams, child and parent queries, opening and length refused"
                    );
                }
                "layer-wiring" => println!(
                    "matched native opening and {} prefix calls",
                    key.check_wiring(expected, &bytes).unwrap()
                ),
                _ => {
                    let err = key.verify(expected, &bytes).unwrap_err();
                    assert!(matches!(err, dsig_sheetpan::StepError::Verifier(_)));
                    println!("refused layer {depth} {err:?}");
                }
            }
        }
        "project" | "project-wiring" | "check-projected" | "reject-projected" => {
            let start = Instant::now();
            let key = graph.register_projected().unwrap();
            let setup = start.elapsed();
            let start = Instant::now();
            let bytes = fs::read(dest).unwrap();
            match action {
                "project-wiring" => println!("{}", key.check_wiring(expected, &bytes).unwrap()),
                "project" => {
                    let issued = key.prove(expected, &bytes, [79; 32]).unwrap();
                    println!(
                        "SFQ1 {} bytes from {} query={} setup={setup:?} issue={:?}",
                        issued.len(),
                        bytes.len(),
                        key.query_bytes(),
                        start.elapsed()
                    );
                    fs::write(&args[4], issued).unwrap();
                }
                "check-projected" => {
                    key.verify(expected, &bytes).unwrap();
                    println!(
                        "SFQ1 verified {} bytes query={} setup={setup:?} decision={:?}",
                        bytes.len(),
                        key.query_bytes(),
                        start.elapsed()
                    );
                    let mut wrong = expected;
                    wrong[0] ^= 1;
                    assert!(key.verify(wrong, &bytes).is_err());
                    let q = 8 + (nodes.len() - 1) * 32;
                    for at in [
                        0,
                        8,
                        q,
                        q + key.query_bytes() - 1,
                        q + key.query_bytes(),
                        bytes.len() - 1,
                    ] {
                        let mut bad = bytes.clone();
                        bad[at] ^= 1;
                        assert!(key.verify(expected, &bad).is_err());
                    }
                    assert!(key.verify(expected, &bytes[..bytes.len() - 1]).is_err());
                    let mut extra = bytes.clone();
                    extra.push(0);
                    assert!(key.verify(expected, &extra).is_err());
                    let other = plan(false, true, &[single.relation(), single.relation()], nodes)
                        .unwrap()
                        .with_fold_profile(profile);
                    assert!(
                        other
                            .register_projected()
                            .unwrap()
                            .verify(expected, &bytes)
                            .is_err()
                    );
                    assert!(graph.verify_folded(expected, &bytes).is_err());
                    println!("wrong key, tip, seams, challenge, tag and framing refused");
                }
                _ => {
                    let err = key.verify(expected, &bytes).unwrap_err();
                    assert!(matches!(err, dsig_sheetpan::StepError::Verifier(_)));
                    println!("refused {err:?}");
                }
            }
        }
        "replace-opening" => {
            let original = fs::read(&args[4]).unwrap();
            let start = Instant::now();
            let key = graph.register_compact_fold().unwrap();
            let packet = key.prove(expected, &original, [63; 32]).unwrap();
            println!(
                "SFC1 {} bytes from {} in {:?}",
                packet.len(),
                original.len(),
                start.elapsed()
            );
            fs::write(dest, packet).unwrap();
        }
        "check-replacement" | "reject-replacement" => {
            let packet = fs::read(dest).unwrap();
            let start = Instant::now();
            let key = graph.register_compact_fold().unwrap();
            let setup = start.elapsed();
            let now = Instant::now();
            let result = key.verify(expected, &packet);
            if action == "reject-replacement" {
                let err = result.unwrap_err();
                assert!(matches!(err, dsig_sheetpan::StepError::Verifier(_)));
                println!("refused {err:?}");
                return;
            }
            result.unwrap();
            println!(
                "SFC1 verified {} bytes setup={setup:?} decision={:?}",
                packet.len(),
                now.elapsed()
            );
            let mut wrong = expected;
            wrong[2] ^= 1;
            assert!(key.verify(wrong, &packet).is_err());
            let offset = 8 + (nodes.len() - 1) * 32;
            for at in [0, 8, offset, offset + 16, packet.len() - 1] {
                let mut bad = packet.clone();
                bad[at] ^= 1;
                assert!(key.verify(expected, &bad).is_err());
            }
            assert!(key.verify(expected, &packet[..packet.len() - 1]).is_err());
            let mut extra = packet.clone();
            extra.push(0);
            assert!(key.verify(expected, &extra).is_err());
            assert!(graph.verify_folded(expected, &packet).is_err());
            assert!(
                plan(false, true, relations, nodes)
                    .unwrap()
                    .register_compact_fold()
                    .is_err()
            );
            let alternate = plan(false, true, &[single.relation(), single.relation()], nodes)
                .unwrap()
                .with_fold_profile(profile);
            assert!(
                alternate
                    .register_compact_fold()
                    .unwrap()
                    .verify(expected, &packet)
                    .is_err()
            );
            println!("wrong tip, prefix, key, schema and framing refused");
        }
        "opening-fixture" => {
            let key = graph.register_folded().unwrap();
            let fixture = key
                .opening_fixture(expected, &fs::read(dest).unwrap())
                .unwrap();
            fs::write(&args[4], fixture).unwrap();
        }
        "check-wiring" => {
            let bytes = fs::read(dest).unwrap();
            let trace = graph.check_fold_witness(expected, &bytes).unwrap();
            let control = graph.inspect_bridge(expected, &bytes).unwrap();
            assert_eq!(trace.aligned_state, control.aligned_state);
            assert_eq!(trace.claim, control.claim);
            if let Some(out) = args.get(4) {
                fs::write(out, trace.statement).unwrap();
            }
            println!(
                "registered verifier, 29-coordinate claim and aligned state match, {} transcript calls",
                trace.transcript_calls
            );
        }
        "fold-join" => {
            let source = fs::read(&args[4]).unwrap();
            let start = Instant::now();
            let packet = graph.fold_join(expected, &source, [87; 32]).unwrap();
            println!(
                "SFR2 {} bytes from {} in {:?}",
                packet.len(),
                source.len(),
                start.elapsed()
            );
            fs::write(dest, packet).unwrap();
        }
        "check-folded" | "reject-folded" | "decision" => {
            let packet = fs::read(dest).unwrap();
            let start = Instant::now();
            let key = graph.register_folded().unwrap();
            let setup = start.elapsed();
            let now = Instant::now();
            let result = key.verify(expected, &packet);
            if action == "reject-folded" {
                let err = result.unwrap_err();
                assert!(matches!(err, dsig_sheetpan::StepError::Verifier(_)));
                println!("refused {err:?}");
                return;
            }
            result.unwrap();
            println!(
                "SFR2 verified {} bytes setup={setup:?} decision={:?} dimensions={:?}",
                packet.len(),
                now.elapsed(),
                key.dimensions()
            );
            if action == "check-folded" {
                println!("{}", key.weight_cost());
                let mut wrong = expected;
                wrong[3] ^= 1;
                assert!(key.verify(wrong, &packet).is_err());
                for offset in [0, 8, 40, packet.len() - 1] {
                    let mut damaged = packet.clone();
                    damaged[offset] ^= 1;
                    assert!(key.verify(expected, &damaged).is_err());
                }
                let alternate = plan(false, true, &[single.relation(), single.relation()], nodes)
                    .unwrap()
                    .with_fold_profile(profile);
                assert!(matches!(
                    alternate.verify_folded(expected, &packet),
                    Err(dsig_sheetpan::StepError::Verifier(_))
                ));
                assert!(key.verify(expected, &packet[..packet.len() - 1]).is_err());
                for other in [
                    FoldProfile::Standard,
                    FoldProfile::Compact,
                    FoldProfile::ThreeStage,
                ] {
                    if other != profile {
                        let different = plan(false, true, relations, nodes)
                            .unwrap()
                            .with_fold_profile(other);
                        assert!(matches!(
                            different.verify_folded(expected, &packet),
                            Err(dsig_sheetpan::StepError::Verifier(_))
                        ));
                    }
                }
                let mut extra = packet;
                extra.push(0);
                assert!(key.verify(expected, &extra).is_err());
                println!(
                    "wrong rate or schedule, key, tip, altered intermediates, tag, opening, truncation and trailing bytes refused"
                );
            }
        }
        "compact" => {
            let proof = fs::read(&args[4]).unwrap();
            let t = Instant::now();
            let reduced = graph.compact(expected, &proof, [23; 32]).unwrap();
            println!(
                "SDC1 bytes={} original={} proving={:?}",
                reduced.len(),
                proof.len(),
                t.elapsed()
            );
            fs::write(dest, reduced).unwrap();
        }
        "check-compact" | "reject-compact" => {
            let proof = fs::read(dest).unwrap();
            let t = Instant::now();
            let key = dsig_sheetpan::transition::join::wrap::opening::Key::register().unwrap();
            let setup = t.elapsed();
            let verify = Instant::now();
            let decision = graph.verify_compact(expected, &proof, &key);
            if action == "reject-compact" {
                println!("rejected SDC1 {:?}", decision.unwrap_err());
                return;
            }
            decision.unwrap();
            println!(
                "SDC1 cold bytes={} setup={setup:?} verify={:?}",
                proof.len(),
                verify.elapsed()
            );
            let mut other = expected;
            other[0] ^= 1;
            assert!(graph.verify_compact(other, &proof, &key).is_err());
            assert!(graph.verify(expected, &proof).is_err());
            for size in [0, proof.len() - 1] {
                assert!(
                    graph
                        .verify_compact(expected, &proof[..size], &key)
                        .is_err()
                );
            }
            let mut bad = proof.clone();
            bad.push(0);
            assert!(graph.verify_compact(expected, &bad, &key).is_err());
        }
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
                // Diagnostic inputs only. Admission consumes the original
                // receipt and the receiver's pinned graph, never these files.
                let mut roots = replay.opening.commitment.root.to_vec();
                roots.extend(replay.opening.pcs.inner_roots[0]);
                for tree in &replay.canopies {
                    for digest in tree {
                        roots.extend(digest);
                    }
                }
                fs::write(dest.with_extension("roots"), roots).unwrap();
                let state: Vec<_> = replay
                    .aligned_state
                    .iter()
                    .flat_map(|word| word.to_le_bytes())
                    .collect();
                fs::write(dest.with_extension("state"), state).unwrap();
                let mut claim = Vec::new();
                for x in replay.claim.0.iter().chain([&replay.claim.1]) {
                    for word in x.0 {
                        claim.extend(word.0.to_le_bytes());
                    }
                }
                fs::write(dest.with_extension("claim"), claim).unwrap();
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
