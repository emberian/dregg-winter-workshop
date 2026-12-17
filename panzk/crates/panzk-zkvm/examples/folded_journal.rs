//! Independent payment segments, a folded suffix, and a local Lair publication.
//! Run with scripts/check-folded-journal or scripts/check-payment-tree.
//! Public fixtures and deterministic seeds.
use dsig_sheetpan::transition::join::prefix::{FoldProfile, ProofTree, Segment, TreeNode};
use panzk_zkvm::{
    anchor_powercall::AnchorPortalHost,
    bushel_host::{
        AnchorView, BushelHost, CertGrade, Digest50, FloorChecker, MacKeyring, MetaState,
        OrderingDomain, table_digest,
    },
    captp_vat::{MlDsa44VatSigner, WormholeSigner},
    fixed_point_recursion::checkpoint::EndpointJournal,
    lair::Lair,
    sem_vm::{HashSpongeKind, SemVmProgram},
    word_ivc::sem::{EndpointIvc, Invocation},
};
use std::{env, fs, time::Instant};
const PROFILE: FoldProfile = FoldProfile::ThreeStage;
type Root = [u64; 4];
const LANES: usize = 4;
const HASH: HashSpongeKind = HashSpongeKind::TurboShake12;
fn program() -> SemVmProgram {
    SemVmProgram::from_lean_book_bytes(include_bytes!("../tests/sem_payment/payment.sembook"))
        .unwrap()
        .with_hash_kind(HASH)
}
fn root([a, b, c]: [u64; 3]) -> Root {
    HASH.hash64([0x4452475041590001, a, b, c, 17, 19, 23, 29])
}
fn fresh<'a>(key: &'a EndpointIvc<'a>, projected: bool) -> EndpointJournal<'a> {
    if projected {
        return EndpointJournal::projected(key, [7; 32], root([1_000_000, 0, 0])).unwrap();
    }
    EndpointJournal::segmented(key, [7; 32], root([1_000_000, 0, 0]), PROFILE).unwrap()
}
// Independent public arithmetic for the expected checkpoint. Only the
// producer gets the arena. Both alternatives occur in every block.
fn block(
    first: usize,
    issue: bool,
    mut state: [u64; 3],
) -> (
    Vec<(Invocation, Vec<u64>)>,
    Vec<(Invocation, Root)>,
    [u64; 3],
) {
    let mut witness = vec![];
    let mut requested = vec![];
    for i in first..first + LANES {
        let x = 17 + (i as u64 * 3) % 11;
        let y = if i % 3 == 1 { 23 } else { 0 };
        let op = Invocation {
            entry: usize::from(y > 0),
            args: [x, y],
        };
        let [a, b, c] = state;
        if issue {
            witness.push((op, vec![a, b, c, 0, 17, 19, 23, 29]));
        }
        let fees = 1 + u64::from(y > 0);
        state = [a - x - y - fees, b + x + y, c + fees];
        requested.push((op, root(state)));
    }
    (witness, requested, state)
}
struct NoUpgrades;
impl FloorChecker for NoUpgrades {
    fn check(&self, _: &Digest50, _: &Digest50, _: &[u8]) -> bool {
        false
    }
}
fn main() {
    let mut args = env::args().skip(1).peekable();
    let projected = args.next_if(|s| s == "--project").is_some();
    let index: usize = if projected && args.next_if(|s| s == "--index").is_some() {
        args.next().unwrap().parse().unwrap()
    } else {
        0
    };
    let leaves: usize = if projected && args.next_if(|s| s == "--leaves").is_some() {
        args.next().unwrap().parse().unwrap()
    } else {
        2
    };
    let action = args.next().expect("payment role");
    assert!(args.next().is_none(), "extra arguments");
    let tree = projected
        && matches!(
            action.as_str(),
            "tree"
                | "tree-check"
                | "wrap-tree"
                | "wrap-check"
                | "wrap-refuse"
                | "outer-tree"
                | "outer-check"
                | "outer-false"
                | "outer-refuse"
                | "tree-detached"
                | "tree-reject"
                | "matrix"
                | "matrix-check"
                | "matrix-detached"
                | "matrix-reject"
        );
    if index > 0 {
        assert!(matches!(
            action.as_str(),
            "second" | "third" | "detached" | "join" | "fold" | "project"
        ));
    }
    let program = program();
    let key = EndpointIvc::register(&program, &[0, 1], LANES).unwrap();
    let mut journal = fresh(&key, projected);
    let (genesis, _) = journal.frontiers().unwrap();
    let mut requests = vec![];
    let mut state = [1_000_000, 0, 0];
    let from_block = 1 + 2 * index;
    let issuing = match action.as_str() {
        "first" => Some(0),
        "second" => Some(from_block),
        "third" | "detached" => Some(from_block + 1),
        _ => None,
    };
    let mut arenas = vec![];
    let blocks = if tree { 1 + 2 * leaves } else { from_block + 2 };
    for n in 0..blocks {
        let (w, r, next) = block(n * LANES, issuing == Some(n), state);
        requests.extend(r);
        arenas.extend(w);
        state = next;
    }
    if tree {
        return payment_tree(&key, journal, &requests, &action);
    }
    let start_cursor = key
        .extend(genesis, &requests[..from_block * LANES])
        .unwrap();
    let start = Instant::now();
    match action.as_str() {
        "first" | "second" | "third" | "detached" => {
            let n = issuing.unwrap() * LANES;
            let mut cursor = key.extend(genesis, &requests[..n]).unwrap();
            if action == "detached" {
                cursor.history[1] ^= 1;
            }
            let (end, frame) = key
                .append(cursor, None, &arenas, [(n as u8).wrapping_add(1); 32])
                .unwrap();
            assert_eq!(end, key.extend(cursor, &requests[n..n + LANES]).unwrap());
            fs::write(&action, &frame).unwrap();
            println!("{action} {} bytes {:?}", frame.len(), start.elapsed());
        }
        "join" => {
            let (tip, proof) = key
                .segment_join(start_cursor, [LANES as u64; 2], PROFILE)
                .unwrap()
                .prove(
                    &[
                        key.unframe(&fs::read("second").unwrap()).unwrap(),
                        key.unframe(&fs::read("third").unwrap()).unwrap(),
                    ],
                    [31; 32],
                )
                .unwrap();
            fs::write("bridge", &proof).unwrap();
            fs::write(
                "tip",
                tip.into_iter()
                    .flat_map(u64::to_le_bytes)
                    .collect::<Vec<_>>(),
            )
            .unwrap();
            println!("bridge {} bytes {:?}", proof.len(), start.elapsed());
        }
        "checkpoint" => {
            let u = journal
                .verify_extension(&requests[..LANES], &fs::read("first").unwrap())
                .unwrap();
            journal.advance(&u).unwrap();
            assert_eq!(journal.frontiers().unwrap().1, start_cursor);
            fs::write("image", journal.checkpoint()).unwrap();
            fs::write("pin", journal.pin()).unwrap();
        }
        "fold" => {
            let graph = key
                .segment_join(start_cursor, [LANES as u64; 2], PROFILE)
                .unwrap();
            let tip = fs::read("tip").unwrap();
            let tip = core::array::from_fn(|i| {
                u64::from_le_bytes(tip[i * 8..i * 8 + 8].try_into().unwrap())
            });
            let folded = graph
                .fold_join(tip, &fs::read("bridge").unwrap(), [43; 32])
                .unwrap();
            fs::write("folded", &folded).unwrap();
            println!("folded {} bytes {:?}", folded.len(), start.elapsed());
        }
        "project" if projected => {
            let graph = key
                .segment_join(start_cursor, [LANES as u64; 2], PROFILE)
                .unwrap();
            let tip: [u8; 32] = fs::read("tip").unwrap().try_into().unwrap();
            let tip = core::array::from_fn(|i| {
                u64::from_le_bytes(tip[i * 8..i * 8 + 8].try_into().unwrap())
            });
            let projected = graph.register_projected().unwrap();
            let packet = projected
                .prove(tip, &fs::read("folded").unwrap(), [79; 32])
                .unwrap();
            fs::write("projected", &packet).unwrap();
            println!(
                "projected {} bytes {:?}, public query {} bytes",
                packet.len(),
                start.elapsed(),
                projected.query_bytes()
            );
        }
        "reject-detached" => {
            let mut wrong = key.extend(genesis, &requests[..2 * LANES]).unwrap();
            wrong.history[1] ^= 1;
            let tip = key
                .extend(wrong, &requests[2 * LANES..])
                .unwrap()
                .commitment();
            let packet = fs::read(if projected { "projected" } else { "folded" }).unwrap();
            let graph = key
                .segment_join(start_cursor, [LANES as u64; 2], PROFILE)
                .unwrap();
            let err = if projected {
                graph.register_projected().unwrap().verify(tip, &packet)
            } else {
                graph.verify_folded(tip, &packet)
            }
            .unwrap_err();
            assert!(matches!(err, dsig_sheetpan::StepError::Verifier(_)));
            println!(
                "refused disconnected segment with its actual tip {} bytes {err:?}",
                packet.len()
            );
        }
        "anchor" => {
            let image = fs::read("image").unwrap();
            let pin: [u8; 32] = fs::read("pin").unwrap().try_into().unwrap();
            let mut journal = journal.resume(&image, pin).unwrap();
            let bytes = fs::read(if projected { "projected" } else { "folded" }).unwrap();
            let steps = &requests[LANES..];
            let update = journal
                .verify_folded_extension(steps, LANES, &bytes)
                .unwrap();
            println!(
                "cold suffix {} bytes {:?}, count {}",
                bytes.len(),
                start.elapsed(),
                update.head().count()
            );
            let end = key.extend(genesis, &requests).unwrap();
            assert_eq!(update.state(), end.root);
            assert_eq!(update.head().digest(), end.history);
            assert_eq!(update.head().count() as usize, requests.len());
            let check =
                |s: &[(Invocation, Root)], n, b: &[u8]| journal.verify_folded_extension(s, n, b);
            let mut wrong = steps.to_vec();
            wrong[0].1[0] ^= 1;
            assert!(check(&wrong, LANES, &bytes).is_err());
            assert!(check(steps, LANES - 1, &bytes).is_err());
            let other = EndpointJournal::segmented(
                &key,
                [7; 32],
                root([1_000_000, 0, 0]),
                FoldProfile::Compact,
            )
            .unwrap();
            assert_ne!(other.registration(), journal.registration());
            assert!(other.resume(&image, pin).is_err());
            let mut strict =
                EndpointJournal::inductive(&key, [7; 32], root([1_000_000, 0, 0])).unwrap();
            assert!(
                strict
                    .verify_folded_extension(steps, LANES, &bytes)
                    .is_err()
            );
            assert!(strict.advance(&update).is_err());
            let other = fresh(&key, !projected);
            assert_ne!(other.registration(), journal.registration());
            assert!(other.resume(&image, pin).is_err());
            let mut altered = bytes.clone();
            altered[8] ^= 1;
            assert!(check(steps, LANES, &altered).is_err());
            assert!(
                fresh(&key, projected)
                    .verify_folded_extension(steps, LANES, &bytes)
                    .is_err()
            );
            assert_eq!(journal.pin(), pin);

            let signer = MlDsa44VatSigner::from_seed([16; 32]);
            let host = BushelHost::new(
                MacKeyring::new(),
                NoUpgrades,
                MetaState {
                    vk: table_digest(&[]),
                    floor_spec: [0; 50],
                    controller: 1,
                    default_domain: Some(OrderingDomain::LocalPeer),
                    min_conservation_grade: CertGrade::ImmediateZk,
                    transfer_hook: None,
                    method_table: Vec::new(),
                    layout: [1; 50],
                    layout_epoch: 0,
                    ratchet_min_drop: None,
                    current_measure: 0,
                },
                AnchorView {
                    root_era: 10,
                    now_era: 10,
                },
            );
            let mut home = Lair::new(42, 1, signer.public_key(), host);
            let kernel = home.journal_kernel(&journal);
            let mut portal = AnchorPortalHost::new(kernel, 16, 16, true).unwrap();
            let pk = signer.public_key();
            let observe = panzk_zkvm::lair::journal::JournalObservation {
                kernel,
                lair_id: 42,
                signer: &pk,
                next_seq: home.latch.next_seq(),
                latch_head: home.latch.head(),
                before: portal.current_read_roots(),
            };
            let (receipt, entry) = home
                .anchor_journal(&mut portal, &mut journal, &update, &signer)
                .unwrap();
            assert_eq!(receipt.eternal_burned, 1);
            assert!(observe.confirms(pin, journal.pin(), portal.current_read_roots(), &entry));
            assert!(
                home.anchor_journal(&mut portal, &mut journal, &update, &signer)
                    .is_err()
            );
            let mut stale = fresh(&key, projected).resume(&image, pin).unwrap();
            assert!(
                home.anchor_journal(&mut portal, &mut stale, &update, &signer)
                    .is_err()
            );
            assert_eq!(stale.pin(), pin);
            assert_eq!(home.latch.next_seq(), 1);
            assert_eq!(
                fresh(&key, projected)
                    .resume(&journal.checkpoint(), journal.pin())
                    .unwrap()
                    .frontiers()
                    .unwrap()
                    .1,
                end
            );
            println!("confirmed one local Anchorcall, stale pin and restored replay refused");
        }
        _ => panic!("unknown role"),
    }
}

fn payment_tree(
    key: &EndpointIvc<'_>,
    journal: EndpointJournal<'_>,
    requests: &[(Invocation, Root)],
    role: &str,
) {
    use TreeNode::{Join, Leaf, Read};
    let issue = matches!(
        role,
        "tree" | "tree-detached" | "matrix" | "matrix-detached" | "wrap-tree"
    );
    let detached = matches!(
        role,
        "tree-detached" | "tree-reject" | "matrix-detached" | "matrix-reject"
    );
    let genesis = journal.frontiers().unwrap().0;
    let first = key.extend(genesis, &requests[..LANES]).unwrap();
    if !issue {
        // Only the earlier receiver supplies the trusted pin. Check both
        // count and frontier before the independent tree registration.
        let pin = fs::read("pin").unwrap().try_into().unwrap();
        let restored = journal.resume(&fs::read("image").unwrap(), pin).unwrap();
        assert_eq!(restored.head().unwrap().count() as usize, LANES);
        assert_eq!(restored.frontiers().unwrap().1, first);
    }
    let count = (requests.len() / LANES - 1) / 2;
    assert!(count >= 2);
    let mut points = vec![first];
    for (i, block) in requests[LANES..].chunks_exact(LANES).enumerate() {
        let mut prior = *points.last().unwrap();
        if detached && i + 1 == count * 2 {
            prior.history[1] ^= 1;
        }
        points.push(key.extend(prior, block).unwrap());
    }
    let start = Instant::now();
    let counts = [LANES as u64; 2];
    let graphs: Vec<_> = (0..count)
        .map(|i| key.segment_join(points[i * 2], counts, PROFILE).unwrap())
        .collect();
    let leaves: Vec<_> = graphs
        .iter()
        .enumerate()
        .map(|(i, g)| Segment {
            graph: g,
            depth: 1,
            middle: points[2 * i + 1].commitment(),
            tip: points[2 * i + 2].commitment(),
        })
        .collect();
    let mut plan = vec![Leaf; count];
    let mut layer: Vec<_> = (0..count).collect();
    while layer.len() > 1 {
        layer = layer
            .chunks(2)
            .map(|pair| {
                if let [a, b] = pair {
                    plan.push(Join(*a, *b));
                    plan.len() - 1
                } else {
                    pair[0]
                }
            })
            .collect();
    }
    // The final node refers to the leftmost proof as additional evidence.
    plan.push(Read(layer[0], 0));
    let tree = ProofTree::register(&leaves, &plan).unwrap();
    assert_eq!(tree.start(), first.commitment());
    assert_eq!(tree.tip(), points[2 * count].commitment());
    assert_eq!(tree.steps(), (2 * count * LANES) as u64);
    let setup = start.elapsed();
    if role == "wrap-tree" {
        let source = fs::read("parent").unwrap();
        let start = Instant::now();
        let wrapped = tree.wrap_joint(&source, [93; 32]).unwrap();
        println!(
            "SFJ1 {count} leaves {} source bytes -> {} wrapped bytes setup={setup:?} proof={:?}",
            source.len(),
            wrapped.len(),
            start.elapsed()
        );
        fs::write("wrapped", wrapped).unwrap();
        return;
    }
    if role == "outer-tree" || role == "outer-false" {
        let mut source = fs::read("wrapped").unwrap();
        if role == "outer-false" {
            // Re-encode one actual stage-two Merkle sibling. The packet
            // remains canonical and every preceding forest equation is
            // unchanged, so refusal must come from the new opening proof.
            let marker = source
                .windows(8)
                .position(|w| w == b"SFJ1\0\0\0\0")
                .unwrap();
            let mut at =
                marker + 8 + (27 + count.next_power_of_two().ilog2() as usize + 1) * 40 + 25 * 8;
            let read = |source: &[u8], at: &mut usize| {
                let n = u64::from_le_bytes(source[*at..*at + 8].try_into().unwrap()) as usize;
                *at += 8;
                n
            };
            for _ in 0..count {
                let n = read(&source, &mut at);
                at += n * 40;
            }
            for section in 0..4 {
                let n = read(&source, &mut at);
                if section == 3 {
                    let mut op = dsig_slab::SlabOpening::from_bytes(&source[at..at + n]).unwrap();
                    op.pcs.openings[2].siblings[0][0] ^= 1;
                    let altered = op.to_bytes();
                    assert_eq!(altered.len(), n);
                    source[at..at + n].copy_from_slice(&altered);
                }
                at += n;
            }
        }
        let start = Instant::now();
        let candidate = tree.wrap_outer(&source, [119; 32]).unwrap();
        println!(
            "SFO1 {count} leaves {} source bytes -> {} complete bytes setup={setup:?} issue={:?}",
            source.len(),
            candidate.len(),
            start.elapsed()
        );
        fs::write("outer", candidate).unwrap();
        return;
    }
    if role == "outer-check" || role == "outer-refuse" {
        let bytes = fs::read("outer").unwrap();
        let start = Instant::now();
        let result = tree.verify_outer(&bytes);
        if role == "outer-refuse" {
            let error = result.unwrap_err();
            assert!(matches!(error, dsig_sheetpan::StepError::Verifier(_)));
            println!("SFO1 refused false outer opening {error:?}");
        } else {
            result.unwrap();
            println!(
                "SFO1 {count} leaves {} complete bytes setup={setup:?} decision={:?}",
                bytes.len(),
                start.elapsed()
            );
            let mut changed = bytes.clone();
            *changed.last_mut().unwrap() ^= 1;
            assert!(tree.verify_outer(&changed).is_err());
        }
        return;
    }
    if role == "wrap-refuse" {
        let bytes = fs::read("wrapped").unwrap();
        let e = tree.verify_joint(&bytes).unwrap_err();
        assert!(matches!(e, dsig_sheetpan::StepError::Verifier(_)), "{e:?}");
        println!("SFJ1 refused a freshly proved false source {e:?}");
        return;
    }
    if role == "wrap-check" {
        // Only the new receipt and the trusted checkpoint are needed.
        let bytes = fs::read("wrapped").unwrap();
        let start = Instant::now();
        tree.verify_joint(&bytes).unwrap();
        println!(
            "SFJ1 {count} leaves {} bytes setup={setup:?} decision={:?}",
            bytes.len(),
            start.elapsed()
        );
        let marker = bytes.windows(8).position(|b| b == b"SFJ1\0\0\0\0").unwrap();
        let point = marker + 8;
        let value = point + 40 * (27 + count.next_power_of_two().ilog2() as usize);
        let state = value + 40;
        let query = state + 25 * 8 + 8;
        let mut bad = bytes.clone();
        for off in [
            8,
            marker,
            point,
            value - 40,
            value,
            state,
            state + 24 * 8,
            query,
            bytes.len() - 1,
        ] {
            bad[off] ^= 1;
            assert!(
                tree.verify_joint(&bad).is_err(),
                "accepted modified SFJ1 word at {off}"
            );
            bad[off] ^= 1;
        }
        assert!(tree.verify_joint(&bytes[..bytes.len() - 1]).is_err());
        bad.push(0);
        assert!(tree.verify_joint(&bad).is_err());
        assert!(tree.verify(&bytes).is_err());
        let changed = ProofTree::register(&leaves, &plan[..plan.len() - 1]).unwrap();
        assert!(changed.verify_joint(&bytes).is_err());
        println!(
            "SFJ1 refused changed history, tag, opening point, selector, value, duplex rate/capacity, query, final proof, truncation, padding, transport and topology"
        );
        return;
    }
    if role.starts_with("matrix") {
        let t = Instant::now();
        let links = tree.fold_links().unwrap();
        println!(
            "{role} tree setup={setup:?} matrix setup={:?} groups={:?} overhead={}",
            t.elapsed(),
            links.groups(),
            links.overhead()
        );
        let t = Instant::now();
        if issue {
            let original = fs::read("parent").unwrap();
            let candidate = links.prove(&original).unwrap();
            assert_eq!(&candidate[links.overhead()..], original);
            println!(
                "matrix packet {} bytes from {} in {:?}",
                candidate.len(),
                original.len(),
                t.elapsed()
            );
            fs::write("matrix", candidate).unwrap();
        } else {
            let bytes = fs::read("matrix").unwrap();
            let result = links.verify(&bytes);
            if detached {
                let e = result.unwrap_err();
                assert!(matches!(e, dsig_sheetpan::StepError::Verifier(_)));
                println!("refused detached folded tree {e:?}");
                return;
            }
            result.unwrap();
            println!("folded decision {:?}", t.elapsed());
            let start = Instant::now();
            tree.verify(&bytes[links.overhead()..]).unwrap();
            println!("direct decision {:?}", start.elapsed());
            // Alternate the first reader. Hold the tree, inputs and
            // registered key fixed for a like-for-like warm comparison.
            let mut samples = [Vec::new(), Vec::new()];
            for i in 0..8 {
                for route in [i % 2, 1 - i % 2] {
                    let now = Instant::now();
                    if route == 0 {
                        tree.verify(&bytes[links.overhead()..]).unwrap();
                    } else {
                        links.verify(&bytes).unwrap();
                    }
                    samples[route].push(now.elapsed().as_secs_f64() * 1000.0);
                }
            }
            for (name, mut row) in ["direct", "folded"].into_iter().zip(samples) {
                row.sort_by(f64::total_cmp);
                println!(
                    "{name} n=8 min={:.2} median={:.2} max={:.2} ms",
                    row[0],
                    (row[3] + row[4]) / 2.0,
                    row[7]
                );
            }
            assert!(links.overhead() > 88);
            let mut bad = bytes.clone();
            for offset in [
                0,
                8,
                links.overhead() - 41,
                links.overhead() - 1,
                links.overhead() + 8,
                bytes.len() - 1,
            ] {
                bad[offset] ^= 1;
                assert!(links.verify(&bad).is_err(), "changed word at {offset}");
                bad[offset] ^= 1;
            }
            bad[8..88].rotate_left(40);
            assert!(links.verify(&bad).is_err());
            assert!(links.verify(&bytes[..bytes.len() - 1]).is_err());
            assert!(tree.verify(&bytes).is_err());
            let changed = ProofTree::register(&leaves, &plan[..plan.len() - 1]).unwrap();
            assert!(changed.fold_links().unwrap().verify(&bytes).is_err());
            println!(
                "matrix scalar, order, rounds, root, query, source, truncation and topology refused"
            );
        }
        return;
    }
    if issue {
        let packets: Vec<_> = (0..count)
            .map(|i| fs::read(format!("leaf-{i}")).unwrap())
            .collect();
        let children: Vec<_> = packets.iter().map(Vec::as_slice).collect();
        let input: usize = packets.iter().map(Vec::len).sum();
        let start = Instant::now();
        let bytes = tree.prove(&children, [89; 32]).unwrap();
        println!(
            "{role} {} bytes from {count} leaves totaling {input} bytes setup={setup:?} proof={:?}",
            bytes.len(),
            start.elapsed()
        );
        fs::write("parent", bytes).unwrap();
        return;
    }
    let bytes = fs::read("parent").unwrap();
    let start = Instant::now();
    let decision = tree.verify(&bytes);
    if detached {
        let err = decision.unwrap_err();
        assert!(
            matches!(err, dsig_sheetpan::StepError::Verifier(_)),
            "{err:?}"
        );
        println!(
            "refused parent of disconnected right history at actual tip {} bytes {err:?}",
            bytes.len()
        );
        return;
    }
    decision.unwrap();
    let elapsed = start.elapsed();
    println!("{}", tree.check_joint(&bytes).unwrap());
    println!(
        "cold payments 4..{}, {count} leaves plus shared evidence, {} bytes setup={setup:?} decision={:?}",
        requests.len(),
        bytes.len(),
        elapsed
    );
    assert!(tree.verify(&bytes[..bytes.len() - 1]).is_err());
    let mut altered = bytes.clone();
    *altered.last_mut().unwrap() ^= 1;
    assert!(tree.verify(&altered).is_err());
    let mut reversed = plan.clone();
    reversed[count] = Join(1, 0);
    assert!(ProofTree::register(&leaves, &reversed).is_err());
    assert!(
        ProofTree::register(&leaves, &plan[..plan.len() - 1])
            .unwrap()
            .verify(&bytes)
            .is_err()
    );
    let stale = key.segment_join(genesis, counts, PROFILE).unwrap();
    let longer = key
        .segment_join(first, [LANES as u64, (2 * LANES) as u64], PROFILE)
        .unwrap();
    for different in [&stale, &longer] {
        let mut wrong = leaves.clone();
        wrong[0].graph = different;
        assert!(
            ProofTree::register(&wrong, &plan)
                .unwrap()
                .verify(&bytes)
                .is_err()
        );
    }
    println!(
        "stale anchor, reversed order, changed count, changed topology and damaged packet refused"
    );
}
