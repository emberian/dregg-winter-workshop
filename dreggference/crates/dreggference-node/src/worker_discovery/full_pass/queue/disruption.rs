//! Reopen the capacity manager independently of the worker journal.
use super::tests::Job;
use super::*;
use crate::{
    bonsai_engine::meter::{WorkerJournal, WorkerMeter},
    worker_discovery::tests::{advert_with, directory, keys},
};

fn scenario(run: impl FnOnce(Observation<'_>, &ReceiptPqKey, &Path)) {
    let mut dir = directory();
    let (ad, state) = advert_with(1, "https://alpha.test", None, 4, 500, 500, 1000);
    dir.ingest_verified(&ad, &state, 500).unwrap();
    let (_, signer) = keys(1);
    let td = tempfile::tempdir().unwrap();
    let bidders = [Bidder {
        operator: [1; 32],
        payee: [71; 32],
        endpoint: ad.endpoint_url(),
        state: &state,
    }];
    run(
        Observation {
            directory: &dir,
            bidders: &bidders,
            slot: 500,
        },
        &signer,
        td.path(),
    )
}

#[test]
fn refused_activation_commits_clock_and_releases_expired_hold() {
    scenario(|obs, signer, dir| {
        let file = dir.join("queue");
        let at = |slot| Observation { slot, ..obs };
        let mut q = Queue::create(&file, signer, 1, 25).unwrap();
        let a = Job::new(obs, signer, 11);
        let b = Job::new(obs, signer, 12);
        let p = a.proposal(510);
        let receipt = q.reserve(&p, obs).unwrap();
        let before = q.observe(500).unwrap();
        assert_eq!(
            (
                before.held,
                before.active,
                before.available,
                before.next_hold_expiry
            ),
            (1, 0, 0, Some(510))
        );
        // Even a request refused at the journal boundary must commit the
        // authenticated operator slot. Rollback cannot resurrect this hold.
        assert!(q
            .activate_prepared(
                &p,
                at(510),
                &receipt,
                &a.observed(510),
                &dir.join("absent"),
                0
            )
            .is_err());
        let pin = q.snapshot_pin().unwrap();
        assert_ne!(before.snapshot_pin, pin);
        drop(q);
        assert!(Queue::resume_pinned(&file, signer, 1, 25, before.snapshot_pin).is_err());
        let mut q = Queue::resume_pinned(&file, signer, 1, 25, pin).unwrap();
        assert!(q.activate(&p, at(509), &receipt, &a.observed(509)).is_err());
        assert!(q.observe(509).is_err());
        assert_eq!(q.observe(510).unwrap().available, 1);
        let competing = b.proposal(520);
        let sig = q.reserve(&competing, at(510)).unwrap();
        let after = q.snapshot_pin().unwrap();
        assert_eq!(q.reserve(&competing, at(510)).unwrap(), sig);
        assert_eq!(q.snapshot_pin().unwrap(), after);
        assert!(q.activate(&p, at(510), &receipt, &a.observed(510)).is_err());
        q.activate(&competing, at(511), &sig, &b.observed(511))
            .unwrap();
        assert_eq!(q.observe(511).unwrap().available, 0);
    })
}

#[test]
fn winding_down_worker_survives_restart_and_blocks_release_until_stopped() {
    scenario(|obs, signer, dir| {
        let file = dir.join("queue");
        let mut q = Queue::create(&file, signer, 1, 25).unwrap();
        let a = Job::new(obs, signer, 11);
        let p = a.proposal(510);
        let sig = q.reserve(&p, obs).unwrap();
        let handle = q.activate(&p, obs, &sig, &a.observed(500)).unwrap();
        assert!(!handle.past_deadline());
        assert_eq!(handle.recorded_tick(), 0);
        let (running, _) = q.service_lock(handle.record_id()).unwrap();
        let pin = q.snapshot_pin().unwrap();
        drop(q);
        let mut q = Queue::resume_pinned(&file, signer, 1, 25, pin).unwrap();
        assert!(q.service_lock(handle.record_id()).is_err());
        let late = q.observe(600).unwrap();
        assert_eq!((late.active, late.past_deadline, late.available), (1, 1, 0));
        assert!(q.finish(handle, 600).is_err());
        assert_eq!(q.snapshot_pin().unwrap(), late.snapshot_pin);
        drop(running);
        let stopped = q.active().unwrap().pop().unwrap();
        assert!(stopped.past_deadline());
        q.finish(stopped, 600).unwrap();
        let free = q.observe(600).unwrap();
        assert_eq!((free.active, free.available), (0, 1));
        drop(q);
        let mut q = Queue::resume_pinned(&file, signer, 1, 25, free.snapshot_pin).unwrap();
        assert_eq!(q.observe(600).unwrap(), free);
    })
}

#[test]
#[ignore = "loads the registered 2B file, no proof generation"]
fn registered_worker_reopens_without_rebooking() {
    let path = std::env::var_os("DREGG_BONSAI_2B_GGUF").expect("set DREGG_BONSAI_2B_GGUF");
    let model = crate::paid_service::PaidModel::load(Path::new(&path)).unwrap();
    scenario(|obs, signer, dir| {
        let file = dir.join("queue");
        let journal = dir.join("journal");
        let cache = dir.join("cache");
        let at = |slot| Observation { slot, ..obs };
        let mut q = Queue::create(&file, signer, 1, 25).unwrap();
        let a = Job::new(obs, signer, 11);
        let b = Job::new(obs, signer, 12);
        let p = a.proposal(510);
        let sig = q.reserve(&p, obs).unwrap();
        let t = p.terms;
        let scope = p.tender.request().scope;
        let secret = [11; 32];
        drop(
            WorkerMeter::open(
                scope,
                p.leaf,
                [0; 32],
                t.payee_owner_root,
                t.unit_price,
                t,
                &secret,
                [7; 24],
                WorkerJournal::Create(&journal),
            )
            .unwrap(),
        );
        let handle = q
            .activate_prepared(&p, obs, &sig, &a.observed(500), &journal, 0)
            .unwrap();
        let lookup = |id| {
            assert_eq!(id, handle.record_id());
            Ok((a.observed(515), journal.clone()))
        };
        let mut service = q
            .resume_service(&p, at(515), 0, lookup, &model, &[3, 4], 65536, &cache)
            .unwrap();
        assert_eq!(service.worker().voucher().tick, 0);
        let pin = q.checkpoint_service(&service, 515).unwrap();
        drop(q);
        let mut q = Queue::resume_pinned(&file, signer, 1, 25, pin).unwrap();
        assert!(q.reserve(&b.proposal(525), at(515)).is_err());
        assert!(q
            .resume_service(&p, at(515), 0, lookup, &model, &[3, 4], 65536, &cache)
            .is_err());
        assert!(q.finish(q.active().unwrap().pop().unwrap(), 515).is_err());
        drop(service);
        assert!(q
            .resume_service(&p, at(515), 1, lookup, &model, &[3, 4], 65536, &cache)
            .is_err());
        let service = q
            .resume_service(&p, at(515), 0, lookup, &model, &[3, 4], 65536, &cache)
            .unwrap();
        assert_eq!(q.checkpoint_service(&service, 515).unwrap(), pin);
        drop(service);
        q.finish(handle, 515).unwrap();
        q.reserve(&b.proposal(525), at(515)).unwrap();
        assert!(q
            .resume_service(
                &p,
                at(515),
                0,
                |_| panic!("finished"),
                &model,
                &[3, 4],
                65536,
                &cache
            )
            .is_err());
    })
}

#[test]
fn signature_cache_requires_a_current_eligible_hold() {
    scenario(|obs, signer, dir| {
        let file = dir.join("queue");
        let at = |slot| Observation { slot, ..obs };
        let mut q = Queue::create(&file, signer, 2, 25).unwrap();
        let a = Job::new(obs, signer, 11);
        let b = Job::new(obs, signer, 12);
        let p = a.proposal(510);
        let receipt = q.reserve(&p, obs).unwrap();
        let initial = q.snapshot_pin().unwrap();
        assert_eq!(q.reserve(&p, obs).unwrap(), receipt);
        assert_eq!(q.signatures, 1);
        assert_eq!(q.snapshot_pin().unwrap(), initial);
        let mut missing = at(501);
        missing.bidders = &[];
        assert!(q.reserve(&p, missing).is_err());
        assert!(q.reserve(&p, obs).is_err());
        assert_eq!(q.reserve(&p, at(502)).unwrap(), receipt);
        assert_eq!(q.signatures, 1);
        let pin = q.snapshot_pin().unwrap();
        assert_ne!(pin, initial);
        drop(q);
        let mut q = Queue::resume_pinned(&file, signer, 2, 25, pin).unwrap();
        // Re-sign once after reopening. The snapshot stores no signature.
        assert_eq!(q.reserve(&p, at(502)).unwrap(), receipt);
        assert_eq!(q.reserve(&p, at(502)).unwrap(), receipt);
        assert_eq!(q.signatures, 1);
        q.reserve(&b.proposal(520), at(502)).unwrap();
        assert_eq!(q.reserve(&p, at(502)).unwrap(), receipt);
        assert_eq!(q.signatures, 3); // B displaced A.
        q.activate(&p, at(503), &receipt, &a.observed(503)).unwrap();
        assert!(q.last_hold.is_none());
        assert!(q.reserve(&p, at(503)).is_err());
        q.reserve(&b.proposal(520), at(503)).unwrap();
        assert!(q.reserve(&b.proposal(520), at(520)).is_err());
        assert!(q.last_hold.is_none());
        assert_eq!(q.signatures, 4);
        assert_eq!(q.observe(520).unwrap().available, 1);
    })
}
