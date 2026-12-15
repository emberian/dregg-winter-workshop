use super::*;
use crate::dag_pcd::DagPcdSecurityBudget;
use crate::fixed_point_recursion::{
    checkpoint::{EndpointCall, EndpointJournal, EndpointStep, JournalPolicy},
    journal::wrap,
};
use crate::lair::journal::JournalError;
use crate::sem_vm::{HashSpongeKind, SemVmProgram};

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
        "../../../tests/sem_payment/payment.sembook"
    ))
    .unwrap();
    let policy = if recursive {
        JournalPolicy::Recursive(DagPcdSecurityBudget::ZERO_LOSS_128_1M)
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
            .prove_zk(&exec, policy.profile().unwrap(), [0; 32])
            .unwrap()
    };
    let p1 = issue(genesis, first, mid);
    let p2 = issue(mid, second, end);
    let sibling = issue(genesis, pair, end);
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
