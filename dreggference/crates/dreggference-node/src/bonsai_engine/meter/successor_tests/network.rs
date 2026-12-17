//! Two independently valid handoff histories can share a paid donor. The
//! authenticated controller image must agree with the receiver's current
//! publication order, including the absence of any further paid step.
use super::super::{ControllerHistory, GenerationHandoff, PortalHandoff};
use super::*;
use std::path::PathBuf;

const KEY: [u8; 32] = [68; 32];
const BOOK: [u8; 50] = [47; 50];
type Policy<'a> = InferencePolicy<'a, Mldsa44Keyring, observer::Fixed>;

fn controller<R>(
    directory: &Path,
    book: [u8; 50],
    revoked: bool,
    run: impl FnOnce(&mut Policy<'_>) -> R,
) -> R {
    let mut lair = observer::observer(400);
    let mut registry = MembraneRegistry::new();
    registry.create_membrane(1, lair.lair_id, book).unwrap();
    if revoked {
        registry.revoke_membrane(1).unwrap();
    }
    let mut portal = AnchorPortalHost::new([61; 32], 400, 6, false).unwrap();
    run(&mut InferencePolicy {
        lair: &mut lair,
        portal: &mut portal,
        registry: &registry,
        membrane: 1,
        constraint_book: book,
        publication: Some(directory),
    })
}

fn records(directory: &Path) -> BTreeMap<PathBuf, Vec<u8>> {
    fs::read_dir(directory)
        .unwrap()
        .map(|entry| {
            let path = entry.unwrap().path();
            (path.file_name().unwrap().into(), fs::read(&path).unwrap())
        })
        .collect()
}

struct Image<'a> {
    terms: [Terms; 2],
    packet: Option<&'a GenerationHandoff>,
    data: &'a [u8],
    pin: [u8; 32],
}

fn assert_refusal(
    p: &mut Policy<'_>,
    attempt: impl FnOnce(&mut Policy<'_>) -> Result<ControllerHistory, InferenceError>,
) {
    let directory = p.publication.unwrap();
    let files = records(directory);
    let wheel = p.portal.powercall_wheel_commit();
    assert!(attempt(p).is_err());
    assert_eq!(p.portal.current_era(), 400);
    assert_eq!(p.portal.powercall_wheel_commit(), wheel);
    for id in [1, 2] {
        assert!(p.portal.async_powercall(id).is_none());
        assert!(p.lair.soons.get(id).is_none());
        assert!(!p.lair.soons.is_settled(id));
    }
    assert_eq!(records(directory), files);
}

impl Image<'_> {
    fn restore(&self, p: &mut Policy<'_>) -> Result<ControllerHistory, InferenceError> {
        match self.packet {
            Some(packet) => ControllerHistory::restore_network(
                p, SCOPE, self.terms, packet, self.data, &KEY, self.pin,
            ),
            None => {
                ControllerHistory::restore_donor(p, SCOPE, self.terms, self.data, &KEY, self.pin)
            }
        }
    }

    fn refuse(&self, p: &mut Policy<'_>) {
        assert_refusal(p, |p| self.restore(p));
    }

    fn repair(
        &self,
        p: &mut Policy<'_>,
        packet: &GenerationHandoff,
        slot: u64,
    ) -> Result<ControllerHistory, InferenceError> {
        assert!(self.packet.is_none());
        ControllerHistory::recover_published(
            p, SCOPE, self.terms, packet, self.data, &KEY, self.pin, slot,
        )
    }

    fn reopen(&self, p: &mut Policy<'_>, expected: &[(u32, [u8; 32])]) {
        let directory = p.publication.unwrap();
        let files = records(directory);
        let history = self.restore(p).unwrap();
        assert_eq!(history.seal(&KEY).unwrap(), self.data);
        for (i, receipt) in expected.iter().enumerate() {
            let call = history.call(p, i as u64 + 1).unwrap();
            assert_eq!(&p.checkpoint(&call).unwrap(), receipt);
            assert_eq!(
                call.handoff_digest(),
                (i != 0).then(|| self.packet.unwrap().digest())
            );
        }
        assert!(history.call(p, expected.len() as u64 + 1).is_err());
        assert_eq!(records(directory), files);
    }
}

#[test]
fn network_restore_requires_current_published_successor_and_complete_tip() {
    let directory = tempfile::tempdir().unwrap();
    let root = directory.path();
    let published = root.join("published");
    fs::create_dir(&published).unwrap();
    let model = synth_bonsai_model(false, &mut 0x57A9_1ED1);
    let verifier = StapledReplayModel::commit(&model).unwrap();
    let cfg = BonsaiRunConfig {
        chunk_w: 8,
        ..Default::default()
    };
    let custody = [21; 32];
    let new = |owner: u8, path: &Path| {
        InferenceMeter::new(
            &verifier,
            &cfg,
            PROMPT,
            TEMP,
            SCOPE,
            2,
            2,
            if owner == 43 { 403 } else { 500 },
            [owner; 32],
            [42; 32],
            path,
            &custody,
        )
        .unwrap()
    };
    let a = root.join("a");
    let mut donor = new(43, &a);
    let mut buyer_b = new(44, &root.join("b"));
    let mut buyer_c = new(45, &root.join("c"));
    let plan = donor.plan_digest();
    let ab = [*donor.terms(), *buyer_b.terms()];
    let ac = [*donor.terms(), *buyer_c.terms()];

    let (grant_b, grant_c, idle_b, idle_c, paid_b, first, second) =
        controller(&published, BOOK, false, |p| {
            let mut b = ControllerHistory::new_network(p, SCOPE, ab).unwrap();
            let mut c = ControllerHistory::new_network(p, SCOPE, ac).unwrap();
            p.portal.advance_era(401).unwrap();
            let mut worker = operator(ab[0], WorkerJournal::Create(&root.join("worker-a")));
            let mut generation = worker.generation(&model, &cfg, PROMPT, TEMP).unwrap();
            let call = p.request(&mut donor, worker.offer(401).unwrap()).unwrap();
            for history in [&mut b, &mut c] {
                history.observe(p, &call).unwrap();
            }
            let (_, response) = generation.respond(&mut worker, call.nonce(), 401).unwrap();
            let (_, payment) = p.fulfill(&mut donor, &call, response).unwrap();
            assert!(worker.acknowledge(&payment.to_wire_bytes()).unwrap());
            for history in [&mut b, &mut c] {
                history.observe(p, &call).unwrap();
            }
            let first = p.checkpoint(&call).unwrap();
            drop((worker, generation));

            // Both orders below start with the same authenticated donor snapshot.
            let copy = root.join("a-copy");
            fs::copy(&a, &copy).unwrap();
            let alternate = InferenceMeter::resume(
                &verifier, &cfg, PROMPT, TEMP, SCOPE, ab[0], &copy, &custody, first.0, first.1,
                None,
            )
            .unwrap();
            let prefix = records(&published);
            let pre_transfer = b.seal(&KEY).unwrap();
            let original = Image {
                terms: ab,
                packet: None,
                data: &pre_transfer,
                pin: sha256(&[&pre_transfer]),
            };
            controller(&published, BOOK, false, |fresh| {
                original.reopen(fresh, &[first])
            });
            // A losing controller can have a real offer outstanding when the
            // donor expires. This must not become a second paid step.
            let rival_bytes = controller(&published, BOOK, false, |fresh| {
                let mut history = original.restore(fresh).unwrap();
                let path = root.join("rival-buyer");
                fs::copy(&a, &path).unwrap();
                let mut buyer = InferenceMeter::resume(
                    &verifier, &cfg, PROMPT, TEMP, SCOPE, ab[0], &path, &custody, first.0, first.1,
                    None,
                )
                .unwrap();
                let worker_path = root.join("rival-worker");
                fs::copy(root.join("worker-a"), &worker_path).unwrap();
                let mut worker = operator(ab[0], WorkerJournal::ResumeAt(&worker_path, 1));
                let pending = fresh
                    .request(&mut buyer, worker.offer(401).unwrap())
                    .unwrap();
                history.observe(fresh, &pending).unwrap();
                history.seal(&KEY).unwrap()
            });
            let rival = Image {
                data: &rival_bytes,
                pin: sha256(&[&rival_bytes]),
                ..original
            };
            let mut winner =
                PortalHandoff::at_boundary(p.portal, &published, SCOPE, &ab[0], first.0, first.1)
                    .unwrap();
            let grant_b = p
                .handoff(
                    donor,
                    &call,
                    &mut buyer_b,
                    &root.join("grant-b"),
                    &mut winner,
                )
                .unwrap();
            b.transfer(p, &grant_b).unwrap();
            let repaired = controller(&published, BOOK, false, |fresh| {
                rival
                    .repair(fresh, &grant_b, ab[0].expiry_slot)
                    .unwrap()
                    .seal(&KEY)
                    .unwrap()
            });
            controller(&published, BOOK, false, |fresh| {
                let sealed = Image {
                    packet: Some(&grant_b),
                    data: &repaired,
                    pin: sha256(&[&repaired]),
                    ..original
                };
                let restored = sealed.restore(fresh).unwrap();
                assert_eq!(
                    fresh.checkpoint(&restored.call(fresh, 1).unwrap()).unwrap(),
                    first
                );
                assert!(matches!(
                    fresh.portal.async_powercall(2).unwrap().status,
                    panzk_zkvm::anchor_powercall::PowercallStatus::TimedOutRefunded { .. }
                ));
                assert!(!fresh.lair.soons.is_settled(2));
                assert_eq!(restored.seal(&KEY).unwrap(), repaired);
            });
            let idle_b = b.seal(&KEY).unwrap();
            let idle = Image {
                terms: ab,
                packet: Some(&grant_b),
                data: &idle_b,
                pin: sha256(&[&idle_b]),
            };
            controller(&published, BOOK, false, |fresh| {
                original.refuse(fresh);
                idle.reopen(fresh, &[first]);
            });

            // The grant is public but its controller image may not yet
            // have been saved. Repair only from the actual selected grant.
            controller(&published, BOOK, false, |fresh| {
                let files = records(&published);
                for slot in [400, 500] {
                    assert_refusal(fresh, |p| original.repair(p, &grant_b, slot));
                }
                let repaired = original.repair(fresh, &grant_b, 401).unwrap();
                assert_eq!(repaired.seal(&KEY).unwrap(), idle_b);
                let donor_call = repaired.call(fresh, 1).unwrap();
                assert_eq!(fresh.checkpoint(&donor_call).unwrap(), first);
                assert_eq!(records(&published), files);
            });
            for observed in [402, 403, 404] {
                let later = controller(&published, BOOK, false, |fresh| {
                    original
                        .repair(fresh, &grant_b, observed)
                        .unwrap()
                        .seal(&KEY)
                        .unwrap()
                });
                assert_ne!(later, idle_b);
                controller(&published, BOOK, false, |fresh| {
                    Image {
                        data: &later,
                        pin: sha256(&[&later]),
                        ..idle
                    }
                    .reopen(fresh, &[first]);
                    assert_eq!(fresh.portal.current_era(), observed);
                });
            }

            // Cut each leg of publication while the successor is still
            // idle. The donor's paid slot alone blocks resumption after
            // an interrupted index write. The index alone also blocks it.
            let linked = records(&published);
            assert_eq!(linked.len(), prefix.len() + 2);
            for (name, bytes) in &linked {
                if prefix.contains_key(name) {
                    continue;
                }
                let path = published.join(name);
                fs::remove_file(&path).unwrap();
                controller(&published, BOOK, false, |fresh| {
                    original.refuse(fresh);
                    idle.refuse(fresh);
                    assert_refusal(fresh, |p| original.repair(p, &grant_b, 401));
                });
                fs::write(path, bytes).unwrap();
            }
            assert_eq!(records(&published), linked);

            // Simulate an independent local mirror from the same paid prefix.
            // Keep the logical directory name fixed because policy pins its path.
            let selected = root.join("selected");
            fs::rename(&published, &selected).unwrap();
            fs::create_dir(&published).unwrap();
            for (name, bytes) in prefix {
                fs::write(published.join(name), bytes).unwrap();
            }
            let mut winner =
                PortalHandoff::at_boundary(p.portal, &published, SCOPE, &ab[0], first.0, first.1)
                    .unwrap();
            let grant_c = p
                .handoff(
                    alternate,
                    &call,
                    &mut buyer_c,
                    &root.join("grant-c"),
                    &mut winner,
                )
                .unwrap();
            assert_ne!(grant_c.digest(), grant_b.digest());
            c.transfer(p, &grant_c).unwrap();
            let idle_c = c.seal(&KEY).unwrap();
            fs::rename(&published, root.join("alternate")).unwrap();
            fs::rename(&selected, &published).unwrap();

            controller(&published, BOOK, false, |fresh| {
                assert_refusal(fresh, |p| original.repair(p, &grant_c, 401));
            });

            let mut worker = operator(ab[1], WorkerJournal::Create(&root.join("worker-b")));
            worker.accept_handoff(&grant_b).unwrap();
            let mut generation = worker.generation(&model, &cfg, PROMPT, TEMP).unwrap();
            // The donor is now expired. Only the successor may earn a fresh tick.
            p.portal.advance_era(404).unwrap();
            let call = p.request(&mut buyer_b, worker.offer(404).unwrap()).unwrap();
            b.observe(p, &call).unwrap();
            let (_, response) = generation.respond(&mut worker, call.nonce(), 404).unwrap();
            let (_, payment) = p.fulfill(&mut buyer_b, &call, response).unwrap();
            assert!(worker.acknowledge(&payment.to_wire_bytes()).unwrap());
            b.observe(p, &call).unwrap();
            let second = p.checkpoint(&call).unwrap();
            // Once B has an issued tick, replaying only the donor image
            // would erase a paid suffix, even with the correct packet.
            controller(&published, BOOK, false, |fresh| {
                assert_refusal(fresh, |p| original.repair(p, &grant_b, 404));
            });
            assert_eq!((first.0, second.0), (1, 1));
            (
                grant_b,
                grant_c,
                idle_b,
                idle_c,
                b.seal(&KEY).unwrap(),
                first,
                second,
            )
        });

    drop((buyer_b, buyer_c));
    let paid = Image {
        terms: ab,
        packet: Some(&grant_b),
        data: &paid_b,
        pin: sha256(&[&paid_b]),
    };
    let idle = Image {
        terms: ab,
        packet: Some(&grant_b),
        data: &idle_b,
        pin: sha256(&[&idle_b]),
    };
    let other = Image {
        terms: ac,
        packet: Some(&grant_c),
        data: &idle_c,
        pin: sha256(&[&idle_c]),
    };
    let full = records(&published);
    // Refuse even if the alternate receipt is correctly authenticated at
    // its own tip. Reusing this controller then must still recover B.
    controller(&published, BOOK, false, |p| {
        other.refuse(p);
        idle.refuse(p);
        Image {
            packet: Some(&grant_c),
            ..paid
        }
        .refuse(p);
        Image {
            pin: idle.pin,
            ..paid
        }
        .refuse(p);
        paid.reopen(p, &[first, second]);
    });
    controller(&published, [48; 50], false, |p| paid.refuse(p));
    controller(&published, BOOK, true, |p| paid.refuse(p));
    let foreign = root.join("foreign");
    fs::create_dir(&foreign).unwrap();
    for (name, bytes) in &full {
        fs::write(foreign.join(name), bytes).unwrap();
    }
    controller(&foreign, BOOK, false, |p| paid.refuse(p));

    // Restore C against its own actual order to distinguish a conflicting
    // history from an invalid receipt. Now B must be the rejected branch.
    let saved = root.join("paid-order");
    fs::rename(&published, &saved).unwrap();
    fs::rename(root.join("alternate"), &published).unwrap();
    controller(&published, BOOK, false, |p| {
        paid.refuse(p);
        other.reopen(p, &[first]);
    });
    fs::rename(&published, root.join("alternate")).unwrap();
    fs::rename(&saved, &published).unwrap();

    // Missing or torn evidence must never be reconstructed by replay.
    // Check the donor payment, transfer, index and successor payment.
    assert_eq!(full.len(), 4);
    for (name, bytes) in &full {
        let path = published.join(name);
        fs::remove_file(&path).unwrap();
        controller(&published, BOOK, false, |p| paid.refuse(p));
        fs::write(&path, &bytes[..bytes.len() - 1]).unwrap();
        controller(&published, BOOK, false, |p| paid.refuse(p));
        fs::write(&path, bytes).unwrap();
    }
    // The fulfilled donor receipt remains usable for reconciling the
    // original transfer. Reconciliation cannot rewind B's newer payment.
    let b_path = root.join("b");
    let journals = [a.as_path(), b_path.as_path()];
    let before = journals.map(|path| fs::read(path).unwrap());
    controller(&published, BOOK, false, |p| {
        let restored = paid.restore(p).unwrap();
        assert_eq!(p.portal.current_era(), 404);
        assert!(ab[0].expiry_slot <= 404 && ab[1].expiry_slot > 404);
        let old = restored.call(p, 1).unwrap();
        assert_eq!(p.checkpoint(&old).unwrap(), first);
        let mut order =
            PortalHandoff::at_boundary(p.portal, &published, SCOPE, &ab[0], first.0, first.1)
                .unwrap();
        let packet = p
            .recover_handoff(
                &old,
                SCOPE,
                ab,
                journals,
                [&custody, &custody],
                plan,
                PROMPT,
                TEMP,
                &root.join("grant-b"),
                &mut order,
            )
            .unwrap();
        assert_eq!(packet.to_bytes(), grant_b.to_bytes());
        assert_eq!(p.checkpoint(&restored.call(p, 2).unwrap()).unwrap(), second);
    });
    assert_eq!(before, journals.map(|path| fs::read(path).unwrap()));
    assert_eq!(records(&published), full);
}
