//! Exercise the controller, the two private journals and the post-departure
//! auditor together. The SDK service_network example checks pool settlement.
#[path = "../../../../dreggference-sdk/tests/support/observer.rs"]
mod observer;

use super::{
    audit::{Archive, ExpectedCall},
    engine_err,
    policy::{handoff_predecessor, HandoffWinner},
    InferenceCall, InferenceError, InferenceMeter, InferencePolicy, WorkerJournal, WorkerMeter,
};
use crate::bonsai_engine::{fixtures::synth_bonsai_model, BonsaiRunConfig, StapledReplayModel};
use dreggference_wire::{pool5_payword::Pool5PayWordChannelTerms as Terms, receipt::sha256};
use panzk_zkvm::{
    anchor_powercall::AnchorPortalHost, spined::Mldsa44Keyring, captp_vat::MembraneRegistry,
};
use std::{collections::BTreeMap, fs, io::Write, path::Path};

const SCOPE: [u8; 32] = [11; 32];
const TEMP: u32 = 65536;
const PROMPT: &[u32] = &[3, 4, 5, 6, 7, 8, 9];

// A single independent decision, outside both buyer journals. The first
// handle loses connectivity immediately after its durable choice. A new
// handle can only look it up. No in-memory winner survives that boundary.
struct Decision<'a> {
    file: &'a Path,
    predecessor: [u8; 32],
    kernel: [u8; 32],
    pin: (u32, [u8; 32]),
    writable: bool,
}

impl HandoffWinner for Decision<'_> {
    fn validate_publication(&self, directory: Option<&Path>) -> Result<(), InferenceError> {
        assert!(directory.is_none());
        Ok(())
    }

    fn validate_kernel(&self, kernel: [u8; 32]) -> Result<(), InferenceError> {
        if kernel != self.kernel {
            return Err(engine_err("foreign decision kernel"));
        }
        Ok(())
    }

    fn validate_boundary(
        &self,
        predecessor: [u8; 32],
        paid: u32,
        response: [u8; 32],
    ) -> Result<(), InferenceError> {
        if predecessor != self.predecessor || (paid, response) != self.pin {
            return Err(engine_err("foreign decision boundary"));
        }
        Ok(())
    }

    fn lookup(&self, predecessor: [u8; 32]) -> Result<Option<[u8; 32]>, InferenceError> {
        assert_eq!(predecessor, self.predecessor);
        match fs::read(self.file) {
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
            Err(e) => Err(engine_err(e.to_string())),
            Ok(_) if self.writable => Err(engine_err("lost confirmation after choice")),
            Ok(bytes) => {
                assert_eq!(bytes.len(), 64);
                assert_eq!(bytes[..32], predecessor);
                Ok(Some(bytes[32..].try_into().unwrap()))
            }
        }
    }

    fn choose(
        &mut self,
        predecessor: [u8; 32],
        candidate: [u8; 32],
    ) -> Result<[u8; 32], InferenceError> {
        assert!(self.writable, "recovery attempted a second choice");
        assert_eq!(predecessor, self.predecessor);
        let mut file = fs::File::create_new(self.file).unwrap();
        file.write_all(&predecessor).unwrap();
        file.write_all(&candidate).unwrap();
        file.sync_all().unwrap();
        #[cfg(unix)]
        fs::File::open(self.file.parent().unwrap())
            .unwrap()
            .sync_all()
            .unwrap();
        Ok(candidate)
    }
}

fn operator(terms: Terms, journal: WorkerJournal<'_>) -> WorkerMeter {
    let asset = [9; 32];
    let secret = [terms.payee_owner_root[0] + 11; 32];
    let salt = [secret[0]; 24];
    let amount = terms.unit_price * terms.max_ticks;
    let leaf = terms
        .channel_note(asset, amount, &secret, salt)
        .commitment();
    WorkerMeter::open(
        SCOPE,
        leaf,
        asset,
        terms.payee_owner_root,
        terms.unit_price,
        terms,
        &secret,
        salt,
        journal,
    )
    .unwrap()
}

#[test]
fn failed_pending_save_requires_reopening_the_unchanged_frontier() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("buyer");
    let previous = dir.path().join("previous");
    let custody = [21; 32];
    let model = synth_bonsai_model(false, &mut 0x57A9_1ED1);
    let verifier = StapledReplayModel::commit(&model).unwrap();
    let cfg = BonsaiRunConfig {
        chunk_w: 8,
        ..Default::default()
    };
    let mut buyer = InferenceMeter::new(
        &verifier, &cfg, PROMPT, TEMP, SCOPE, 2, 3, 500, [43; 32], [42; 32], &path, &custody,
    )
    .unwrap();
    let terms = *buyer.terms();
    let mut lair = observer::observer(400);
    let book = [47; 50];
    let mut registry = MembraneRegistry::new();
    registry.create_membrane(1, lair.lair_id, book).unwrap();
    let mut portal = AnchorPortalHost::new([61; 32], 400, 6, false).unwrap();
    let mut policy = InferencePolicy {
        lair: &mut lair,
        portal: &mut portal,
        registry: &registry,
        membrane: 1,
        constraint_book: book,
        publication: None,
    };
    let before = fs::read(&path).unwrap();
    let wheel = policy.portal.powercall_wheel_commit();
    let offer = super::VrfServerCommitment::commit(&[7; 32]);
    // Fail the replacement itself, before the portal may publish the request.
    // A crash after rename but before the controller records the nonce is a
    // different cut. A journal alone cannot supply the missing trusted pin.
    fs::rename(&path, &previous).unwrap();
    fs::create_dir(&path).unwrap();
    let failed = policy.request(&mut buyer, offer);
    assert!(matches!(failed,Err(InferenceError::Gguf(msg)) if msg.contains("meter journal")));
    fs::remove_dir(&path).unwrap();
    fs::rename(&previous, &path).unwrap();

    // A restored writable path must not let this half-admitted object
    // publish its unreturned challenge or generate a second one.
    assert!(buyer.save_pending().is_err());
    assert!(policy.request(&mut buyer, offer).is_err());
    assert_eq!(buyer.released(), 0);
    assert!(buyer.tokens().is_empty());
    assert_eq!(buyer.chain().steps_taken(), 0);
    assert_eq!(policy.portal.powercall_wheel_commit(), wheel);
    assert!(policy.portal.async_powercall(1).is_none());
    assert!(policy.lair.soons.get(1).is_none());
    assert_eq!(fs::read(&path).unwrap(), before);
    drop(buyer);

    let reopen = |nonce| {
        InferenceMeter::resume(
            &verifier, &cfg, PROMPT, TEMP, SCOPE, terms, &path, &custody, 0, [0; 32], nonce,
        )
    };
    let mut buyer = reopen(None).unwrap();
    let call = policy.request(&mut buyer, offer).unwrap();
    assert_eq!(call.id(), 1);
    assert!(policy.portal.async_powercall(1).is_some());
    assert!(policy.lair.soons.get(1).is_some());
    assert_eq!(buyer.released(), 0);
    drop(buyer);
    // The recorded nonce is now necessary even though no tick was issued.
    assert!(reopen(None).is_err());
    assert_eq!(reopen(Some(call.nonce())).unwrap().released(), 0);
}

#[test]
fn interrupted_successor_requires_paid_prefix() {
    let dir = tempfile::tempdir().unwrap();
    let [a, b, aw, bw, record, older] =
        ["a", "b", "aw", "bw", "handoff", "old"].map(|p| dir.path().join(p));
    let custody = [[21; 32], [22; 32]];
    let model = synth_bonsai_model(false, &mut 0x57A9_1ED1);
    let verifier = StapledReplayModel::commit(&model).unwrap();
    let cfg = BonsaiRunConfig {
        chunk_w: 8,
        ..Default::default()
    };
    let new = |i: usize, path: &Path| {
        InferenceMeter::new(
            &verifier,
            &cfg,
            PROMPT,
            TEMP,
            SCOPE,
            2,
            [3, 2][i],
            500,
            [43 + i as u8; 32],
            [42; 32],
            path,
            &custody[i],
        )
        .unwrap()
    };
    let mut donor = new(0, &a);
    let mut next = new(1, &b);
    let terms = [*donor.terms(), *next.terms()];
    let plan = donor.plan_digest();

    let mut lair = observer::observer(400);
    let book = [47; 50];
    let mut registry = MembraneRegistry::new();
    registry.create_membrane(1, lair.lair_id, book).unwrap();
    let mut revoked = registry.clone();
    revoked.revoke_membrane(1).unwrap();
    let mut portal = AnchorPortalHost::new([61; 32], 400, 6, false).unwrap();
    let mut policy = InferencePolicy {
        lair: &mut lair,
        portal: &mut portal,
        registry: &registry,
        membrane: 1,
        constraint_book: book,
        publication: None,
    };
    let mut archive = Archive::default();
    let mut expectations = Vec::new();

    // Keep two genuine controller receipts. The earlier one has the right
    // job, lease and authorities, yet is stale after the donor's second pass.
    let mut worker = operator(terms[0], WorkerJournal::Create(&aw));
    let mut generation = worker.generation(&model, &cfg, PROMPT, TEMP).unwrap();
    let [first, last] = [1, 2].map(|tick| {
        let offer = worker.offer(400).unwrap();
        let call = policy.request(&mut donor, offer).unwrap();
        let (_, response) = generation.respond(&mut worker, call.nonce(), 400).unwrap();
        if tick == 1 {
            let pending = fs::read(&a).unwrap();
            policy.publication = Some(dir.path());
            assert!(policy.fulfill(&mut donor, &call, response.clone()).is_err());
            assert_eq!(donor.released(), 0);
            assert_eq!(fs::read(&a).unwrap(), pending);
            assert!(policy.checkpoint(&call).is_err());
            policy.publication = None;
        }
        let (_, frame) = policy.fulfill(&mut donor, &call, response.clone()).unwrap();
        assert_eq!(frame.tick, tick);
        assert!(worker.acknowledge(&frame.to_wire_bytes()).unwrap());
        if tick == 1 {
            fs::copy(&a, &older).unwrap();
        }
        expectations.push(ExpectedCall::confirmed(&policy, &call, terms[0], SCOPE).unwrap());
        archive.push(call.nonce(), offer, response).unwrap();
        call
    });
    let paid = worker.paid_frame().unwrap();
    let pin = policy.checkpoint(&last).unwrap();
    assert_eq!(pin.0, 2);
    assert_eq!(generation.state().pos, 8);
    drop(worker);

    assert!(policy
        .prepare_handoff(&donor, &first, &next, &record)
        .is_err());
    assert!(!record.exists());
    let before_retirement = dir.path().join("unretired");
    fs::copy(&a, &before_retirement).unwrap();
    // The same worker, price, custody and job on a separate funded endpoint
    // still require a different transfer. Prepare both, authorize only B.
    let c = dir.path().join("c");
    let alternate = new(1, &c);
    let alternate_terms = *alternate.terms();
    assert_ne!(alternate_terms.pay_root, terms[1].pay_root);
    let other_record = dir.path().join("other-grant");
    let losing_pin = policy
        .prepare_handoff(&donor, &last, &alternate, &other_record)
        .unwrap();
    assert!(policy
        .prepare_handoff(&donor, &last, &next, &other_record)
        .is_err());
    drop(alternate);
    let candidate = policy
        .prepare_handoff(&donor, &last, &next, &record)
        .unwrap();
    assert_ne!(candidate, losing_pin);
    let predecessor = handoff_predecessor(SCOPE, &terms[0]);
    assert_ne!(predecessor, handoff_predecessor([23; 32], &terms[0]));
    assert_ne!(predecessor, handoff_predecessor(SCOPE, &terms[1]));
    let decision = dir.path().join("independent-decision");
    let reader = || Decision {
        file: &decision,
        kernel: [61; 32],
        pin,
        predecessor,
        writable: false,
    };
    let keys = [&custody[0], &custody[1]];

    // Another process has genuine copies of the exact paid donor and the
    // unused recipient. Simulate a crash after the choice and before either
    // local write, leaving both that copy and the live donor unretired.
    let fresh_a = dir.path().join("fresh-a");
    fs::copy(&a, &fresh_a).unwrap();
    let fresh_b = dir.path().join("fresh-b");
    fs::copy(&b, &fresh_b).unwrap();
    let copies = [fresh_a.as_path(), fresh_b.as_path()];
    let copy_snapshot = || copies.map(|path| fs::read(path).unwrap());
    let before = copy_snapshot();
    let retry = |p: &InferencePolicy<'_, Mldsa44Keyring, observer::Fixed>,
                 winner: &mut Decision<'_>| {
        p.recover_handoff(
            &last, SCOPE, terms, copies, keys, plan, PROMPT, TEMP, &record, winner,
        )
    };
    // Even a writable authority must not choose in a different order
    // or for a different paid response on the same lease.
    for mut wrong in [
        Decision {
            kernel: [62; 32],
            writable: true,
            ..reader()
        },
        Decision {
            pin: (pin.0, [0; 32]),
            writable: true,
            ..reader()
        },
    ] {
        assert!(retry(&policy, &mut wrong).is_err());
        assert!(!decision.exists());
        assert_eq!(before, copy_snapshot());
    }
    assert!(retry(
        &policy,
        &mut Decision {
            writable: true,
            ..reader()
        }
    )
    .is_err());
    assert_eq!(before, copy_snapshot());
    assert_eq!(reader().lookup(predecessor).unwrap(), Some(candidate));

    // Even before either donor has a tombstone, the same authoritative tip
    // cannot migrate to the separately funded C. Do not alter either file.
    let prior_c = fs::read(&c).unwrap();
    let losing = policy.recover_handoff(
        &last,
        SCOPE,
        [terms[0], alternate_terms],
        [&before_retirement, &c],
        keys,
        plan,
        PROMPT,
        TEMP,
        &other_record,
        &mut reader(),
    );
    assert!(
        matches!(losing, Err(InferenceError::Gguf(msg)) if msg == "another successor won the handoff")
    );
    assert_eq!(before[0], fs::read(&before_retirement).unwrap());
    assert_eq!(prior_c, fs::read(&c).unwrap());
    assert_eq!(before, copy_snapshot());
    policy.registry = &revoked;
    assert!(retry(&policy, &mut reader()).is_err());
    assert_eq!(before, copy_snapshot());
    policy.registry = &registry;
    assert_eq!(retry(&policy, &mut reader()).unwrap().digest(), candidate);
    let after = copy_snapshot();
    assert_ne!(before[0], after[0]);
    assert_ne!(before[1], after[1]);
    let grant = policy
        .handoff(donor, &last, &mut next, &record, &mut reader())
        .unwrap();
    assert_eq!(grant.digest(), candidate);
    assert_eq!(next.released(), 0);
    assert!(next.tokens().is_empty());
    assert_eq!(next.inherited_tokens(), grant.tokens());
    assert!(next.state().state_bit_eq(generation.state(), false));
    drop(generation);
    drop(next);

    // Every refused recovery must leave the two authoritative files alone.
    let recover = |p: &InferencePolicy<'_, Mldsa44Keyring, observer::Fixed>,
                   call: &InferenceCall,
                   paths: [&Path; 2],
                   keys: [&[u8; 32]; 2],
                   location: &Path| {
        p.recover_handoff(
            call,
            SCOPE,
            terms,
            paths,
            keys,
            plan,
            PROMPT,
            TEMP,
            location,
            &mut reader(),
        )
    };
    let paths = [a.as_path(), b.as_path()];
    let snapshot = || paths.map(|path| fs::read(path).unwrap());
    let initial = snapshot();
    assert_eq!(initial, after);
    // Neither local tombstones nor linked receipts authorize reconstructing
    // a vanished external winner. Restore it before continuing the test.
    let parked = dir.path().join("parked-decision");
    fs::rename(&decision, &parked).unwrap();
    assert!(recover(&policy, &last, paths, keys, &record).is_err());
    assert_eq!(initial, snapshot());
    assert!(!decision.exists());
    fs::rename(&parked, &decision).unwrap();
    let pristine = fs::read(&record).unwrap();
    assert!(recover(&policy, &first, paths, keys, &record).is_err());
    assert!(recover(&policy, &last, [&older, &b], keys, &record).is_err());
    let missing = dir.path().join("missing");
    assert!(recover(&policy, &last, [&a, &missing], keys, &record).is_err());
    assert!(recover(&policy, &last, [&before_retirement, &b], keys, &record).is_err());
    assert!(recover(&policy, &last, paths, keys, &other_record).is_err());
    let untouched = fs::read(&c).unwrap();
    assert!(policy
        .recover_handoff(
            &last,
            SCOPE,
            [terms[0], alternate_terms],
            [&a, &c],
            keys,
            plan,
            PROMPT,
            TEMP,
            &other_record,
            &mut reader(),
        )
        .is_err());
    assert_eq!(untouched, fs::read(&c).unwrap());
    assert!(recover(&policy, &last, [&b, &a], keys, &record).is_err());
    assert!(recover(&policy, &last, paths, [keys[1], keys[0]], &record).is_err());
    let changed = dir.path().join("changed");
    for offset in [0, 32, pristine.len() - 1] {
        let mut data = pristine.clone();
        data[offset] ^= 1;
        fs::write(&changed, &data).unwrap();
        assert!(recover(&policy, &last, paths, keys, &changed).is_err());
    }
    policy.registry = &revoked;
    assert!(recover(&policy, &last, paths, keys, &record).is_err());
    policy.registry = &registry;
    let mut later = policy.portal.clone();
    later.advance_era(terms[1].expiry_slot).unwrap();
    let expired = InferencePolicy {
        portal: &mut later,
        lair: &mut *policy.lair,
        registry: &registry,
        membrane: 1,
        constraint_book: book,
        publication: None,
    };
    assert!(recover(&expired, &last, paths, keys, &record).is_err());
    assert_eq!(pristine, fs::read(&record).unwrap());
    assert_eq!(initial, snapshot());
    let recovered = recover(&policy, &last, paths, keys, &record).unwrap();
    assert_eq!(recovered.to_bytes(), grant.to_bytes());
    assert_eq!(initial, snapshot());

    // Retirement blocks further generation but does not invalidate collection.
    assert!(InferenceMeter::resume(
        &verifier,
        &cfg,
        PROMPT,
        TEMP,
        SCOPE,
        terms[0],
        &a,
        &custody[0],
        2,
        pin.1,
        None
    )
    .is_err());
    assert!(InferenceMeter::resume_handoff(
        &verifier,
        &cfg,
        PROMPT,
        TEMP,
        SCOPE,
        terms[0],
        &a,
        &custody[0],
        2,
        pin.1,
        None,
        &grant
    )
    .is_err());
    assert_eq!(
        InferenceMeter::recover_confirmed_frame(&a, SCOPE, terms[0], 2, pin.1).unwrap(),
        paid
    );
    assert_eq!(
        operator(terms[0], WorkerJournal::Resume(&aw)).paid_frame(),
        Some(paid)
    );
    assert!(operator(terms[0], WorkerJournal::ResumeAt(&aw, 2))
        .accept_handoff(&grant)
        .is_err());

    let resume = |tick, digest, pending| {
        InferenceMeter::resume_handoff(
            &verifier,
            &cfg,
            PROMPT,
            TEMP,
            SCOPE,
            terms[1],
            &b,
            &custody[1],
            tick,
            digest,
            pending,
            &recovered,
        )
    };
    assert!(resume(pin.0, pin.1, None).is_err());
    assert!(InferenceMeter::resume(
        &verifier,
        &cfg,
        PROMPT,
        TEMP,
        SCOPE,
        terms[1],
        &b,
        &custody[1],
        0,
        [0; 32],
        None
    )
    .is_err());

    let mut next = resume(0, [0; 32], None).unwrap();
    let mut worker = operator(terms[1], WorkerJournal::Create(&bw));
    worker.accept_handoff(&recovered).unwrap();
    assert!(worker.accept_handoff(&recovered).is_err());
    let generation = worker.generation(&model, &cfg, PROMPT, TEMP).unwrap();
    assert!(generation.state().state_bit_eq(next.state(), false));
    policy.portal.advance_era(410).unwrap();
    let offer = worker.offer(410).unwrap();
    let call = policy.request(&mut next, offer).unwrap();
    assert_eq!(call.handoff_digest(), Some(grant.digest()));
    drop((generation, worker, next));

    // Recover both endpoints with the original nonce and commitment.
    // A duplicate transfer cannot reset the in-flight request either.
    let in_flight = snapshot();
    assert_eq!(
        recover(&policy, &last, paths, keys, &record)
            .unwrap()
            .digest(),
        grant.digest()
    );
    assert_eq!(in_flight, snapshot());
    assert!(resume(0, [0; 32], None).is_err());
    assert!(resume(0, [0; 32], Some([0; 32])).is_err());
    let mut next = resume(0, [0; 32], Some(call.nonce())).unwrap();
    assert!(policy.request(&mut next, offer).is_err());
    let mut worker = operator(terms[1], WorkerJournal::ResumeAt(&bw, 0));
    assert_eq!(worker.pending_offer(), Some(offer));
    assert!(worker.generation(&model, &cfg, PROMPT, TEMP).is_err());
    worker.accept_handoff(&grant).unwrap();
    let mut generation = worker.generation(&model, &cfg, PROMPT, TEMP).unwrap();
    let (selected, response) = generation.respond(&mut worker, call.nonce(), 410).unwrap();
    assert_eq!(
        worker
            .pending_for(
                call.nonce(),
                verifier.model_commitment(),
                Some((PROMPT, TEMP))
            )
            .unwrap(),
        response
    );
    assert!(worker
        .pending_for([0; 32], verifier.model_commitment(), None)
        .is_err());
    // The predecessor's first frame has the right tick number, but its
    // preimage cannot be reused even with the successor's channel label.
    let (tick, digest) = policy.checkpoint(&first).unwrap();
    let mut foreign =
        InferenceMeter::recover_confirmed_frame(&older, SCOPE, terms[0], tick, digest).unwrap();
    assert_eq!(foreign.tick, 1);
    assert!(worker.acknowledge(&foreign.to_wire_bytes()).is_err());
    foreign.tab_id = terms[1].app_tag();
    assert!(worker.acknowledge(&foreign.to_wire_bytes()).is_err());
    assert_eq!(worker.pending_response().unwrap(), response);

    // Cut after the successor's receipt, before payment persistence.
    let saved = dir.path().join("pending");
    fs::rename(&b, &saved).unwrap();
    fs::create_dir(&b).unwrap();
    assert!(policy.fulfill(&mut next, &call, response.clone()).is_err());
    assert_eq!(next.released(), 0);
    assert_eq!(worker.voucher().tick, 0);
    let confirmed = policy.checkpoint(&call).unwrap();
    assert_eq!(confirmed, (1, sha256(&[&response])));
    drop((next, worker));
    fs::remove_dir(&b).unwrap();
    fs::rename(saved, &b).unwrap();
    assert!(resume(1, confirmed.1, None).is_err());
    let mut next = resume(0, [0; 32], Some(call.nonce())).unwrap();
    let mut worker = operator(terms[1], WorkerJournal::Resume(&bw));
    assert_eq!(
        worker
            .pending_for(call.nonce(), verifier.model_commitment(), None)
            .unwrap(),
        response
    );
    assert!(worker.pending_for(call.nonce(), [0; 32], None).is_err());
    let (_, frame) = policy
        .fulfill(&mut next, &call, worker.pending_response().unwrap())
        .unwrap();
    assert_eq!(frame.tick, 1);
    assert_eq!(next.tokens(), [selected]);
    assert_eq!(next.chain().steps_taken(), 3);
    assert_eq!(next.chain(), generation.chain());
    assert!(policy.fulfill(&mut next, &call, response.clone()).is_err());
    assert!(worker.acknowledge(&frame.to_wire_bytes()).unwrap());
    assert!(!worker.acknowledge(&frame.to_wire_bytes()).unwrap());
    assert_eq!(worker.accepted_tokens(), [selected]);
    expectations.push(ExpectedCall::confirmed(&policy, &call, terms[1], SCOPE).unwrap());
    archive.push(call.nonce(), offer, response).unwrap();
    drop((worker, next));

    // A late retry must not restore the successor to tick zero.
    let advanced = snapshot();
    assert_eq!(
        recover(&policy, &last, paths, keys, &record)
            .unwrap()
            .digest(),
        grant.digest()
    );
    assert_eq!(advanced, snapshot());
    assert!(resume(0, [0; 32], None).is_err());
    let restored = resume(1, confirmed.1, None).unwrap();
    assert_eq!(restored.chain(), generation.chain());
    assert!(restored.state().state_bit_eq(generation.state(), false));

    let report = archive
        .verify(&verifier, &cfg, PROMPT, TEMP, &expectations)
        .unwrap();
    assert_eq!(report.final_chain, restored.chain().digest());
    assert_eq!(report.tokens, [grant.tokens(), &[selected]].concat());
    assert_eq!(
        report.channel_ticks,
        BTreeMap::from([(terms[0].app_tag(), 2), (terms[1].app_tag(), 1)])
    );
    report
        .check_effects(
            &BTreeMap::from([(terms[0].app_tag(), 6), (terms[1].app_tag(), 2)]),
            10,
        )
        .unwrap();
}

mod network;
