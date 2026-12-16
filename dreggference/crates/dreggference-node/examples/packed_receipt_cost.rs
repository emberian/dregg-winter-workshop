//! Isolate CPU work on the packed buyer. No paid service or actual prompt.
//! Optionally pass private_purchase to time its real mailbox retry loop.
use dark_pouw::stream_reinspire::{
    ksk_upload_dispute58_root, StreamReinsPireProfile, StreamSession, WorkerReceipt,
};
use dark_pouw::xof::SeedSource;
use dregg_id::ed448::{Ed448Signature, Ed448SigningKey};
use dreggference_node::worker_ed448::{WorkerQueryAuth, WorkerStreamReceipt};
use dreggference_wire::pool5_payword::ShieldedPayWordPayer;
use dreggference_wire::pq_receipt::PqAttestation;
use std::{hint::black_box, time::Instant};
use std::{
    io::Write,
    path::Path,
    process::{Command, Stdio},
};

fn mailbox(exe: &Path) {
    let dir = tempfile::tempdir().unwrap();
    let mut payer =
        ShieldedPayWordPayer::new([10; 32], [11; 32], 5, 2, 500, [12; 32], [13; 32]).unwrap();
    let mut first = std::time::Duration::ZERO;
    let mut retry = first;
    for i in 1..=4 {
        let wire = payer.issue_tick(i).unwrap().to_wire_bytes();
        let t = payer.terms();
        for attempt in 0..3 {
            let lost = attempt < 2;
            let start = Instant::now();
            let mut r = Command::new(exe)
                .arg(if lost { "deliver-drop" } else { "deliver" })
                .arg(dir.path())
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .spawn()
                .unwrap();
            let mut pipe = r.stdin.take().unwrap();
            for part in [
                &t.pay_root,
                &t.payee_owner_root,
                &t.payer_refund_owner_root,
                &[11; 32],
            ] {
                pipe.write_all(part).unwrap();
            }
            pipe.write_all(&wire).unwrap();
            drop(pipe);
            let out = r.wait_with_output().unwrap();
            assert_eq!(out.status.code(), Some(if lost { 75 } else { 0 }));
            if lost {
                assert!(out.stdout.is_empty());
            } else {
                assert_eq!(out.stdout, [i as u8]);
            }
            if attempt == 0 {
                first += start.elapsed()
            } else {
                retry += start.elapsed()
            }
        }
    }
    eprintln!("mailbox four first deliveries {first:?}, eight reopens {retry:?}");
}

fn main() {
    let p = StreamReinsPireProfile::Everyday80.params();
    let sess = StreamSession::new_single(&p, &[5; 32], &SeedSource::OsEntropy).unwrap();
    let key = ksk_upload_dispute58_root(sess.upload()).unwrap();
    let client = Ed448SigningKey::from_seed([0x31; 57]);
    let worker = Ed448SigningKey::from_seed([0x42; 57]);
    let mut wr = WorkerReceipt {
        manifest_root: [1; 32],
        layer_idx: 13,
        query_sha256: [2; 32],
        b_star_sha256: [3; 32],
        y_col_merkle_root: [5; 32],
        seq: 17,
        worker_pubkey: worker.verifying_key().0,
        signature: [0; 114],
    };
    wr.signature = worker.sign(&wr.signing_bytes()).0;
    let auth = WorkerQueryAuth::sign([4; 32], 17, [6; 32], key, 20, 0, &client);
    let rc = WorkerStreamReceipt {
        channel: auth.channel,
        worker: worker.verifying_key(),
        model_id: 1,
        matrix_idx: 13,
        m_rows: 1,
        seq: 17,
        issued_slot: 20,
        query_root: auth.query_root,
        ksk_root: key,
        y_root: [7; 32],
        b_star_root: [8; 32],
        fee: 0,
        signature: Ed448Signature([0; 114]),
        pq: PqAttestation::UNSIGNED,
    }
    .sign(&worker);
    let bytes = rc.to_compact_bytes();
    let exe = std::env::args_os().nth(1);
    for _ in 0..3 {
        if let Some(exe) = &exe {
            mailbox(Path::new(exe));
        }
        let t = Instant::now();
        for _ in 0..96 {
            assert_eq!(
                black_box(ksk_upload_dispute58_root(black_box(sess.upload()))),
                Some(key)
            );
        }
        eprintln!("96 uncached KSK roots {:?}", t.elapsed());
        // One payment session stages the key once before the query loop.
        assert_eq!(sess.packed_ksk_root(), Some(key));
        let t = Instant::now();
        for _ in 0..96 {
            assert_eq!(black_box(&sess).packed_ksk_root(), Some(key));
        }
        eprintln!("96 cached KSK roots {:?}", t.elapsed());
        let t = Instant::now();
        for i in 1..=96 {
            black_box(WorkerQueryAuth::sign(
                [4; 32], i, [6; 32], key, 20, 0, &client,
            ));
        }
        eprintln!("sign client {:?}", t.elapsed());
        let t = Instant::now();
        for _ in 0..96 {
            assert!(black_box(&wr).verify_strict());
        }
        eprintln!("worker legacy {:?}", t.elapsed());
        let t = Instant::now();
        for _ in 0..96 {
            assert!(black_box(&auth).verify());
        }
        eprintln!("client verify {:?}", t.elapsed());
        let t = Instant::now();
        for _ in 0..96 {
            let got =
                WorkerStreamReceipt::from_compact_bytes(black_box(&bytes), &rc.pq.pk).unwrap();
            got.verify_against_client_auth(&auth, &[8; 32], 20, 64)
                .unwrap();
        }
        eprintln!("stream+client verify {:?}", t.elapsed());
    }
}
