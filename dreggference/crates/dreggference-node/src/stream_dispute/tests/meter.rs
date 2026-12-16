//! A signed worker answer, its court evidence and a cumulative meter proof on separate clocks.
use super::*;
use crate::defense_journal::DefenseJournal;
use aikwua_telemetry::{
    batch::Sample,
    defense::{Archive, Enrollment, Error, Job},
    pq_meter::{fp, EnrolledStaticPk, HostBoundaryDiode},
    state_chain::{prove_epoch, MeterState, TransitionWitness},
    SecurityTier,
};
use dreggference_wire::{
    mldsa44::mldsa44_verify,
    protocol::{COURT_WINDOW_SLOTS, DEFAULT_DISPUTE_OPEN_SLOTS},
};
use std::time::Instant;

#[test]
fn metered_worker_survives_restart_and_court_expiry() {
    check_meter_retention(4_098, None);
}

#[test]
fn metered_worker_compacts_one_file_without_losing_the_live_opening() {
    check_meter_retention(17, None);
}

#[test]
#[ignore = "requires receiver-checked configuration histories from scripts/check-consensus-wave"]
fn signed_opening_after_policy_change() {
    let marks: [u64; 2] = serde_json::from_str(&std::env::var("HISTORY_WATERMARKS").unwrap()).unwrap();
    check_meter_retention(17, Some(marks));
}

fn check_meter_retention(gap: u64, history: Option<[u64; 2]>) {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("worker.defenses");
    let meter_dir = tempfile::tempdir().unwrap();
    let worker = SigningKey::from_bytes(&[0x77; 32]);
    let pq = ReceiptPqKey::from_ed25519(&worker);
    let client = SigningKey::from_bytes(&[0x33; 32]);
    let key = EnrolledStaticPk::enroll_from_seed(7, [21; 32]);
    let diode = HostBoundaryDiode::new([0x42; 32]);
    let mut private = MeterState::genesis(7, key.pk_leaf(), [fp(1), fp(2)]);
    let enrollment = Enrollment {
        meter_id: 7,
        enrolled_pk_leaf: key.pk_leaf(),
        genesis: private.commit(),
        tier: SecurityTier::Everyday80,
        max_energy: 100_000,
        max_high_links: 500,
    };
    let params = StreamParams::insecure_test(128);
    let crs = [0x42; 32];
    let matrix = make_real_ptq1_worker(256, 256, 0xA11CE_5801);
    let server = StreamReinsPireServer::setup(&params, &crs, 0, &matrix, 2).unwrap();
    let sketch = server.build_direct_sketch().unwrap();
    let mut tickets = Vec::new();
    let mut answers = Vec::new();
    let mut roots = Vec::new();
    let mut defense_bytes = 0;
    let worker_pk = worker.verifying_key().to_bytes();
    const CONTEXT: &[u8] = b"DRGCHN/AKWDEF/v1";
    const FIRST: u64 = 10_002;
    for seq in 1..=2u64 {
        let slot = FIRST + (seq - 1) * gap;
        let seed = seq.to_le_bytes();
        let session =
            StreamSession::new(&params, &crs, 2, &SeedSource::FixedForBenchmark(&seed)).unwrap();
        let (query, pending) = session
            .encrypt(&server.layer.public, &vec![1; 512])
            .unwrap();
        let pre = server.prestage(session.upload()).unwrap();
        let (response, scan) = server.respond(&query, &pre).unwrap();
        let auth = SignedStreamQueryAuth::sign(
            [0xc5; 32],
            seq,
            &query,
            session.upload(),
            slot - 2,
            5_000,
            &client,
        )
        .unwrap();
        let (signed, defense) = produce_signed_stream_receipt_from_scan(
            auth.channel,
            1,
            0,
            seq,
            slot,
            auth.fee,
            &query,
            session.upload(),
            &response,
            &scan,
            &worker,
            &pq,
        )
        .unwrap();
        signed
            .verify_against_client_auth(&auth, &response, slot + 3, 10)
            .unwrap();
        assert_eq!(signed.receipt.worker, worker_pk);
        assert_eq!(&signed.pq.pk, pq.pk());
        session
            .verify_and_decrypt(
                pending,
                &server.layer.public,
                &response,
                &server.mask_public,
                &sketch,
            )
            .unwrap();
        let job = Job {
            receipt: signed.digest(),
            diode: diode.epoch_nonce_commit(7, seq),
        };
        let mut archive = Archive::reopen(meter_dir.path(), enrollment, &tickets).unwrap();
        assert_eq!(archive.head(), (seq - 1, private.commit()));
        let (public, next, proof, timings) = prove_epoch(
            &TransitionWitness {
                samples: vec![Sample { power: 33, link: 5 }; 128],
                prev_state: private,
                next_salt: [fp(11 + seq), fp(22 + seq)],
                meter_key: key.clone(),
                host_nonce_commit: job.challenge(),
                max_total_energy: enrollment.max_energy,
                max_total_high_links: enrollment.max_high_links,
            },
            enrollment.tier,
            [seq as u8; 32],
        )
        .unwrap();
        assert!(matches!(
            archive.admit(
                Job {
                    receipt: [0; 32],
                    ..job
                },
                &public,
                &proof
            ),
            Err(Error::Chain(_))
        ));
        // Retain the answer before issuing a ticket. Meter verification alone
        // cannot answer a dispute against the worker's signed Y root.
        let expected = defense.open_y_args(1, 139).unwrap();
        let (mut journal, _) = DefenseJournal::open_at(&path, slot).unwrap();
        let start = Instant::now();
        journal
            .append_at((auth.channel, seq), slot, slot, &[defense])
            .unwrap();
        let sync = start.elapsed();
        drop(journal);
        let bytes: u64 = std::fs::read_dir(dir.path())
            .unwrap()
            .map(|entry| entry.unwrap().metadata().unwrap().len())
            .sum();
        let admission = archive.admit(job, &public, &proof).unwrap();
        assert!(matches!(
            archive.admit(job, &public, &proof),
            Err(Error::DuplicateJob)
        ));
        assert_eq!(archive.head(), (seq, next.commit()));
        let sig = pq
            .sign_message(&admission.ticket.evidence, CONTEXT)
            .unwrap();
        eprintln!("meter seq={seq} proof={}B prove={:?} verify={:?} epoch={}B store={:?} defense={}B sync={sync:?} receipt={}B ticket=96B signature={}B",
             proof.byte_len(),timings.total(),admission.verification,admission.bytes,admission.retention,bytes-defense_bytes,signed.to_bytes().len(),sig.len());
        defense_bytes = bytes;
        roots.push(signed.receipt.y_root);
        answers.push((signed.to_bytes(), sig, expected));
        tickets.push(admission.ticket);
        private = next;
    }

    let boundary = FIRST + DEFAULT_DISPUTE_OPEN_SLOTS + COURT_WINDOW_SLOTS;
    let (mut journal, _) = DefenseJournal::open_at(&path, boundary).unwrap();
    for (ticket, (receipt, sig, opening)) in tickets.iter().zip(&answers) {
        let signed = SignedStreamReceipt::from_bytes(receipt).unwrap();
        assert_eq!(signed.receipt.worker, worker_pk);
        assert_eq!(&signed.pq.pk, pq.pk());
        assert!(signed.verify_worker_sig());
        assert_eq!(ticket.job.receipt, signed.digest());
        assert!(mldsa44_verify(pq.pk(), &ticket.evidence, CONTEXT, sig));
        let (key, defenses) = journal
            .find_by_y_root(&signed.receipt.y_root)
            .unwrap()
            .unwrap();
        assert_eq!(key, (signed.receipt.tab, signed.receipt.seq));
        assert_eq!(&defenses[0].open_y_args(1, 139).unwrap(), opening);
    }
    drop(journal);
    if let Some([steady, extended]) = history {
        // The test controller replays both histories before issuing the two
        // local disposal clocks. Each copy starts with the same signed bytes.
        assert_eq!((steady, extended), (65_000, 55_000));
        for (mark, retain) in [(steady, false), (extended, true)] {
            let copy = dir.path().join(format!("copy-{mark}"));
            std::fs::copy(&path, &copy).unwrap();
            let (mut reopened, _) = DefenseJournal::open_at(&copy, mark).unwrap();
            for (index, root) in roots.iter().enumerate() {
                let result = reopened.find_by_y_root(root).unwrap();
                assert_eq!(result.is_some(), retain);
                if let Some((key, bundle)) = result {
                    assert_eq!(key, ([0xc5; 32], index as u64 + 1));
                    assert_eq!(bundle[0].open_y_args(1, 139).unwrap(), answers[index].2);
                }
            }
            eprintln!("slot 65000, disposal clock {mark}, signed openings retained={retain}");
        }
    }
    let before = std::fs::metadata(&path).unwrap().len();
    let (mut journal, _) = DefenseJournal::open_at(&path, boundary + 1).unwrap();
    assert!(journal.find_by_y_root(&roots[0]).unwrap().is_none());
    let (key, kept) = journal.find_by_y_root(&roots[1]).unwrap().unwrap();
    assert_eq!(key, ([0xc5; 32], 2));
    assert_eq!(kept[0].open_y_args(1, 139).unwrap(), answers[1].2);
    drop(journal);
    let after = std::fs::metadata(&path).unwrap().len();
    if gap == 17 {
        assert!(after < before);
    }
    let (mut journal, _) = DefenseJournal::open_at(&path, boundary + gap).unwrap();
    let (_, live) = journal.find_by_y_root(&roots[1]).unwrap().unwrap();
    assert_eq!(live[0].open_y_args(1, 139).unwrap(), answers[1].2);
    drop(journal);
    let (mut journal, recovered) = DefenseJournal::open_at(&path, boundary + gap + 1).unwrap();
    assert!(recovered.is_empty());
    assert!(journal.find_by_y_root(&roots[1]).unwrap().is_none());
    let idle = std::fs::metadata(&path).unwrap().len();
    assert!(idle < after);
    eprintln!("meter gap={gap} active bytes {before} -> {after} -> {idle}");
    assert!(matches!(
        Archive::reopen(meter_dir.path(), enrollment, &tickets[..1]),
        Err(Error::StaleTickets)
    ));
    let start = Instant::now();
    let archive = Archive::reopen(meter_dir.path(), enrollment, &tickets).unwrap();
    assert_eq!(archive.head(), (2, private.commit()));
    eprintln!(
        "meter two-epoch replay={:?}, retained after court expiry",
        start.elapsed()
    );
}
