use super::*;
use crate::dag_pcd::DagPcdSecurityBudget;
use crate::fixed_point_recursion::{
    checkpoint::{EndpointCall, EndpointJournal, EndpointStep, JournalPolicy},
    journal::wrap,
};
use crate::lair::journal::JournalError;
use crate::sem_vm::{HashSpongeKind, SemVmProgram, SemHidingPolicy, SemProveOptions};

#[test]
fn payment_fork_and_resume() {
    exercise(false);
}

#[test]
#[ignore = "requires a registered payment journal with a q29/188 predecessor"]
fn recursive_payment_fork_and_resume() {
    exercise(true);
}

fn exercise(recursive: bool) {
    let program = SemVmProgram::from_lean_book_bytes(include_bytes!(
        "../../../../panzk-zkvm/tests/sem_payment/payment.sembook"
    ))
    .unwrap();
    let policy = if recursive {
        JournalPolicy::BudgetedLeaf(DagPcdSecurityBudget::ZERO_LOSS_128_1M)
    } else {
        JournalPolicy::default()
    };
    let root = |[a, b, c]: [u64; 3]| {
        program
            .hash_kind()
            .hash64([0x4452475041590001, a, b, c, 17, 19, 23, 29])
    };
    let genesis = [100, 0, 0];
    let mid = [82, 17, 1];
    let end = [58, 40, 2];
    let first = EndpointCall {
        entry_region: 0,
        arg0: 17,
        arg1: 0,
        fuel_limit: 2,
        ret0: 4,
        fuel_out: 0,
    };
    let second = EndpointCall { arg0: 23, ..first };
    let pair = EndpointCall {
        entry_region: 1,
        arg1: 23,
        ..first
    };
    let issue = |[a, b, c]: [u64; 3], call: EndpointCall, after: [u64; 3]| {
        let before = root([a, b, c]);
        let exec = program
            .execute(
                call.entry_region,
                call.arg0,
                call.arg1,
                call.fuel_limit,
                before,
                vec![a, b, c, 0, 17, 19, 23, 29],
            )
            .unwrap();
        assert_eq!(
            exec.statement,
            call.statement(&program, before, root(after))
        );
        program
            .prove(&exec, &SemProveOptions::new(SemHidingPolicy::new(policy.profile().unwrap(), dsig_binfield::Destination::Offchain), [0; 32]))
            .unwrap()
    };
    let p1 = issue(genesis, first, mid);
    let p2 = issue(mid, second, end);
    let sibling = issue(genesis, pair, end);
    // The leaf grammars of a single payment and of the pair, the inputs of `panzk-fp-pcs-emit
    // --positional --journal`; `registration.json` records each distinct one.
    if let (true, Some(dir)) = (recursive, std::env::var_os("DWW_WRITE_GRAMMARS")) {
        let profile = policy.profile().unwrap();
        for (name, call, before, after, proof) in
            [("grammar0", first, genesis, mid, &p1), ("grammar1", pair, genesis, end, &sibling)]
        {
            let stmt = call.statement(&program, root(before), root(after));
            let grammar = program.registered_grammar(&stmt, proof, profile).unwrap();
            std::fs::write(std::path::Path::new(&dir).join(name), grammar).unwrap();
        }
    }
    let start = || EndpointJournal::new(&program, policy, [7; 32], root(genesis)).unwrap();
    let mut journal = start();
    let (mut home, key) = make_test_lair(42, 16);
    let mut portal = AnchorPortalHost::new(home.journal_kernel(&journal), 16, 6, true).unwrap();
    let a = EndpointStep {
        call: first,
        after: root(mid),
        proof: &p1,
    };
    let b = EndpointStep {
        call: second,
        after: root(end),
        proof: &p2,
    };
    let ab = EndpointStep {
        call: pair,
        after: root(end),
        proof: &sibling,
    };
    let verify = |j: &EndpointJournal<'_>, step: &EndpointStep<'_>| {
        j.verify_suffix(std::slice::from_ref(step))
    };
    let winner = verify(&journal, &a).unwrap();
    let loser = verify(&journal, &ab).unwrap();
    assert!(verify(&journal, &b).is_err());
    assert!(journal.verify_suffix(&[]).is_err());
    assert!(verify(&journal, &EndpointStep { call: second, ..a }).is_err());
    assert!(
        verify(
            &journal,
            &EndpointStep {
                after: root(end),
                ..a
            }
        )
        .is_err()
    );
    let parent = recursive.then(|| {
        let bytes = wrap(
            &program,
            &first.statement(&program, root(genesis), root(mid)),
            &p1,
            winner.head(),
            None,
        );
        journal.compare_parent(&winner, &bytes).unwrap();
        assert!(journal.compare_parent(&loser, &bytes).is_err());
        bytes
    });
    let observer_pk = key.public_key();
    let observer = crate::lair::journal::JournalObservation {
        kernel: portal.vk_kernel(),
        lair_id: home.lair_id,
        signer: &observer_pk,
        next_seq: home.latch.next_seq(),
        latch_head: home.latch.head(),
        before: portal.current_read_roots(),
    };
    let initial = journal.checkpoint();
    let before = portal.current_read_roots();
    let offline = OfflineSigner(&key, std::cell::Cell::new(0));
    assert_eq!(
        home.anchor_journal(&mut portal, &mut journal, &winner, &offline)
            .unwrap_err(),
        JournalError::Dispatch(LairError::LatchSigningFailed)
    );
    assert_eq!(offline.1.get(), 1);
    assert_eq!(
        home.anchor_journal(
            &mut portal,
            &mut journal,
            &winner,
            &MlDsa44VatSigner::from_seed([3; 32])
        )
        .unwrap_err(),
        JournalError::Registration
    );
    assert_eq!(before, portal.current_read_roots());
    assert_eq!(journal.checkpoint(), initial);
    assert_eq!(home.latch.next_seq(), 0);
    let (r1, entry) = home
        .anchor_journal(&mut portal, &mut journal, &winner, &key)
        .unwrap();
    assert_eq!((r1.eternal_burned, r1.commits_emitted), (1, 1));
    assert!(entry.verify(&key.public_key()));
    assert_eq!(journal.state(), root(mid));
    let saved = journal.checkpoint();
    let pin = journal.pin();
    let anchored = portal.current_read_roots();
    assert!(observer.confirms(winner.previous_pin(), pin, anchored, &entry));
    assert!(!observer.confirms(loser.previous_pin(), loser.next_pin(), anchored, &entry));
    assert!(!observer.confirms(winner.previous_pin(), pin, before, &entry));
    drop(journal);
    // Resume the independent application receiver. Lair and anchor remain live.
    assert!(start().resume(&initial, pin).is_err());
    assert!(start().resume(&saved[..67], pin).is_err());
    let mut changed = saved;
    changed[67] ^= 1;
    assert!(start().resume(&changed, pin).is_err());
    let wrong = program.clone().with_hash_kind(HashSpongeKind::TurboShake12);
    assert!(
        EndpointJournal::new(&wrong, policy, [7; 32], root(genesis))
            .unwrap()
            .resume(&saved, pin)
            .is_err()
    );
    let mut live = start().resume(&saved, pin).unwrap();
    for stale in [&winner, &loser] {
        assert!(matches!(
            home.anchor_journal(&mut portal, &mut live, stale, &key),
            Err(JournalError::Proof(_))
        ));
    }
    // Even a receiver still at genesis cannot race the same predecessor again.
    assert_eq!(
        home.anchor_journal(&mut portal, &mut start(), &loser, &key)
            .unwrap_err(),
        JournalError::Dispatch(LairError::AnchorPowercall(
            AnchorPowercallError::NullifierAlreadySpent
        ))
    );
    assert!(verify(&live, &ab).is_err());
    assert_eq!(portal.current_read_roots(), anchored);
    assert_eq!(home.latch.next_seq(), 1);
    let next = verify(&live, &b).unwrap();
    if let Some(previous) = parent {
        let bytes = wrap(
            &program,
            &second.statement(&program, root(mid), root(end)),
            &p2,
            next.head(),
            Some(&previous),
        );
        live.compare_parent(&next, &bytes).unwrap();
        assert!(live.compare_parent(&next, &previous).is_err());
        eprintln!("recursive receipts {} -> {} B", previous.len(), bytes.len());
    }
    let batch = start().verify_suffix(&[a, b]).unwrap();
    assert_eq!(batch.next_pin(), next.next_pin());
    assert_eq!(loser.state(), next.state());
    assert_ne!(loser.head(), next.head());
    let mut audit = start();
    audit.advance(&batch).unwrap();
    assert!(audit.advance(&batch).is_err());
    let (r2, entry2) = home
        .anchor_journal(&mut portal, &mut live, &next, &key)
        .unwrap();
    assert_eq!((r2.eternal_burned, r2.commits_emitted), (1, 1));
    assert!(entry2.verify(&key.public_key()));
    assert_eq!(entry2.prev_head, entry.next_head);
    assert_eq!(home.latch.next_seq(), 2);
    assert_eq!(live.state(), root(end));
    assert_eq!(live.head().unwrap().count(), 2);
    assert_eq!(live.pin(), audit.pin());
    eprintln!(
        "endpoint proofs {} + {} B, shared {} B, image {} B, pin {} B",
        p1.to_bytes().len(),
        p2.to_bytes().len(),
        sibling.to_bytes().len(),
        live.checkpoint().len(),
        live.pin().len()
    );
}

mod induction {
    use super::*;
    use crate::word_ivc::sem::{EndpointIvc, Frontier, Invocation};
    use dsig_sheetpan::StepError;
    use std::path::Path;
    type Root = [u64; 4];
    const LANES: usize = 4;
    const HASH: HashSpongeKind = HashSpongeKind::TurboShake12;
    fn program() -> SemVmProgram {
        SemVmProgram::from_lean_book_bytes(include_bytes!(
            "../../../../panzk-zkvm/tests/sem_payment/payment.sembook"
        ))
        .unwrap()
        .with_hash_kind(HASH)
    }
    fn root([a, b, c]: [u64; 3]) -> Root {
        HASH.hash64([0x4452475041590001, a, b, c, 17, 19, 23, 29])
    }
    fn fresh<'a>(key: &'a EndpointIvc<'a>) -> EndpointJournal<'a> {
        EndpointJournal::inductive(key, [7; 32], root([1_000_000, 0, 0])).unwrap()
    }
    // Independent public arithmetic for the expected checkpoint. Only the
    // producer gets the arena. Both alternatives occur in every block.
    fn block(
        first: usize,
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
            witness.push((op, vec![a, b, c, 0, 17, 19, 23, 29]));
            let fees = 1 + u64::from(y > 0);
            state = [a - x - y - fees, b + x + y, c + fees];
            requested.push((op, root(state)));
        }
        (witness, requested, state)
    }
    #[test]
    fn registration() {
        let p = program();
        let key = EndpointIvc::register(&p, &[0, 1], LANES).unwrap();
        let other = EndpointIvc::register(&p, &[0], LANES).unwrap();
        assert_ne!(key.key_digests().unwrap(), other.key_digests().unwrap());
        assert!(EndpointIvc::register(&p, &[0, 0], LANES).is_err());
        assert!(
            EndpointIvc::register(
                &p.clone().with_hash_kind(HashSpongeKind::Keccak256),
                &[0],
                1
            )
            .is_err()
        );
        let j = fresh(&key);
        let (g, _) = j.frontiers().unwrap();
        let (mut witness, request, _) = block(0, [1_000_000, 0, 0]);
        let mut wrong = request.clone();
        wrong[0].1[0] ^= 1;
        assert_ne!(
            key.extend(g, &request).unwrap(),
            key.extend(g, &wrong).unwrap()
        );
        witness[1].1.pop();
        assert!(key.append(g, None, &witness, [0; 32]).is_err());
        assert!(j.verify_extension(&request, &[]).is_err());
    }

    fn read_frontier(data: &[u8]) -> Frontier {
        assert_eq!(data.len(), 64);
        let word = |i: usize| u64::from_le_bytes(data[8 * i..8 * i + 8].try_into().unwrap());
        Frontier {
            root: core::array::from_fn(word),
            history: core::array::from_fn(|i| word(4 + i)),
        }
    }

    // Fresh processes have no verifier or prover cache. The only previous
    // material supplied to an issuer is the receipt and its public inputs.
    // Receipts are cumulative from genesis, one tree node per block.
    #[test]
    #[ignore = "worker for independent_processes"]
    fn worker() {
        let args = std::env::var("DWW_IVC_JOB").unwrap();
        let args: Vec<u64> = args.split(',').map(|s| s.parse().unwrap()).collect();
        let n = args[1] as usize;
        let blocks = (n / LANES) as u64;
        let p = program();
        let key = EndpointIvc::register(&p, &[0, 1], LANES).unwrap();
        let (genesis, _) = fresh(&key).frontiers().unwrap();
        let frontier = read_frontier(&std::fs::read("frontier").unwrap());
        if args[0] == 1 {
            assert!(!Path::new("prior").exists());
            let receipt = std::fs::read("tip").unwrap();
            let t = std::time::Instant::now();
            key.verify(blocks, genesis, frontier, &receipt).unwrap();
            eprintln!(
                "cold steps={n} verify={:?} receipt={}",
                t.elapsed(),
                receipt.len()
            );
            let mut wrong = frontier;
            wrong.history[1] ^= 1;
            assert!(key.verify(blocks, genesis, wrong, &receipt).is_err());
            assert!(key.verify(blocks + 1, genesis, frontier, &receipt).is_err());
            let mut changed = receipt;
            *changed.last_mut().unwrap() ^= 1;
            assert!(key.verify(blocks, genesis, frontier, &changed).is_err());
            return;
        }
        let (witness, _, next_state) = block(n, [args[2], args[3], args[4]]);
        let prior = (n > 0).then(|| std::fs::read("tip").unwrap());
        if n == LANES {
            // Require complete candidate bytes, then a verifier-side algebra
            // failure at the exact claimed endpoint. The candidate is proved
            // without the issuer's evaluation of the program, so no credit
            // goes to a parse error, a host precheck, or a mismatching
            // public statement.
            let (continuation, _, _) = block(n + LANES, next_state);
            let cycle = key.cycle().unwrap();
            let reject =
                |label: &str, start: Frontier, prev: &[u8], rows: &[(Invocation, Vec<u64>)]| {
                    let (end, witness) = key.block_witness(genesis, Some(start), rows).unwrap();
                    let bytes = cycle
                        .advance_with_quotient(
                            [blocks, 0, 0, 0, 0],
                            prev,
                            &witness,
                            [0; 32],
                            |o, f, q| cycle.quotient(o, f, q),
                        )
                        .unwrap();
                    // Give the next prover the candidate BEFORE asking any
                    // verifier about it. The new block itself is continuous.
                    let (last, descendant) = key
                        .append(genesis, Some((blocks + 1, end, &bytes)), &continuation, [1; 32])
                        .unwrap();
                    let err = key.verify(blocks + 1, genesis, end, &bytes).unwrap_err();
                    assert!(matches!(err, StepError::Verifier(_)), "{err:?}");
                    eprintln!("rejected {label}: bytes={} {err:?}", bytes.len());
                    let err = key
                        .verify(blocks + 2, genesis, last, &descendant)
                        .unwrap_err();
                    assert!(matches!(err, StepError::Verifier(_)), "{err:?}");
                    eprintln!(
                        "rejected descendant of {label}: bytes={} {err:?}",
                        descendant.len()
                    );
                };
            let valid = prior.as_ref().unwrap();
            let mut wrong = frontier;
            wrong.history[0] ^= 1;
            reject("broken predecessor link", wrong, valid, &witness);
            let mut fork = witness.clone();
            fork[1].1[0] += 1;
            reject("discontinuous account", frontier, valid, &fork);
        }
        let t = std::time::Instant::now();
        let (_, bytes) = key
            .append(
                genesis,
                prior.as_deref().map(|proof| (blocks, frontier, proof)),
                &witness,
                [n as u8; 32],
            )
            .unwrap();
        eprintln!(
            "issued steps={} time={:?} receipt={}",
            n + LANES,
            t.elapsed(),
            bytes.len()
        );
        std::fs::write("next", &bytes).unwrap();
    }

    #[test]
    #[ignore = "full recursive proving, about 12 GiB peak"]
    fn independent_processes() {
        let count: usize = std::env::var("DWW_IVC_BLOCKS").map_or(5, |v| v.parse().unwrap());
        assert!((2..=4096).contains(&count));
        let dir = std::env::temp_dir().join(format!(
            "ivc-{}-{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        std::fs::create_dir(&dir).unwrap();
        let p = program();
        let key = EndpointIvc::register(&p, &[0, 1], LANES).unwrap();
        let mut journal = fresh(&key);
        let (mut home, signer) = make_test_lair(42, 16);
        let mut portal =
            AnchorPortalHost::new(home.journal_kernel(&journal), 16, 16, true).unwrap();
        let mut state = [1_000_000, 0, 0];
        let run = |job: String, f: Frontier| {
            let words: Vec<_> = f
                .root
                .into_iter()
                .chain(f.history)
                .flat_map(u64::to_le_bytes)
                .collect();
            std::fs::write(dir.join("frontier"), words).unwrap();
            let result = std::process::Command::new(std::env::current_exe().unwrap())
                .current_dir(&dir)
                .args([
                    "--ignored",
                    "--exact",
                    "lair::tests::journal::induction::worker",
                    "--nocapture",
                    "--test-threads=1",
                ])
                .env("DWW_IVC_JOB", job)
                .output()
                .unwrap();
            eprint!("{}", String::from_utf8_lossy(&result.stderr));
            assert!(
                result.status.success()
                    && String::from_utf8_lossy(&result.stdout).contains("1 passed")
            );
        };
        for i in 0..count {
            let n = i * LANES;
            let (a, b, c) = (state[0], state[1], state[2]);
            run(format!("0,{n},{a},{b},{c}"), journal.frontiers().unwrap().1);
            std::fs::rename(dir.join("next"), dir.join("tip")).unwrap();
            let bytes = std::fs::read(dir.join("tip")).unwrap();
            let (_, mut requests, end) = block(n, state);
            let update = journal.verify_extension(&requests, &bytes).unwrap();
            requests[0].1[0] ^= 1;
            assert!(journal.verify_extension(&requests, &bytes).is_err());
            requests[0].1[0] ^= 1;
            requests.swap(0, 1);
            assert!(journal.verify_extension(&requests, &bytes).is_err());
            let (receipt, entry) = home
                .anchor_journal(&mut portal, &mut journal, &update, &signer)
                .unwrap();
            assert_eq!(receipt.eternal_burned, 1);
            assert!(entry.verify(&signer.public_key()));
            assert!(
                home.anchor_journal(&mut portal, &mut journal, &update, &signer)
                    .is_err()
            );
            assert_eq!(home.latch.next_seq(), (i + 1) as u64);
            state = end;
            journal = fresh(&key)
                .resume(&journal.checkpoint(), journal.pin())
                .unwrap();
            assert_eq!(journal.state(), root(state));
            assert_eq!(journal.head().unwrap().count() as usize, n + LANES);
            assert_eq!(std::fs::read_dir(&dir).unwrap().count(), 2);
        }
        run(
            format!("1,{}", count * LANES),
            journal.frontiers().unwrap().1,
        );
        eprintln!("Final state={state:?} retained {}", dir.display());
    }
}
