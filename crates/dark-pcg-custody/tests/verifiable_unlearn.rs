// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Plastic-memory mesh: three custodian threads over real `UnixStream` sockets, one owner.

use std::collections::{BTreeMap, HashMap};
use std::path::PathBuf;
use std::thread::JoinHandle;

use dark_pcg_custody::dcbor::{decode, encode_to_vec, Cbor};
use dark_pcg_custody::entropy::OsEntropy;
use dark_pcg_custody::field::{self, Ext5};
use dark_pcg_custody::turboshake::TurboShake256;
use dark_pcg_custody::verifiable_unlearn::*;

struct MeshPermit;

static ACTIVE_MESHES: (std::sync::Mutex<usize>, std::sync::Condvar) =
    (std::sync::Mutex::new(0), std::sync::Condvar::new());
const MAX_CONCURRENT_MESHES: usize = 8;

impl MeshPermit {
    fn acquire() -> Self {
        let (lock, cvar) = &ACTIVE_MESHES;
        let mut active = lock.lock().unwrap();
        while *active >= MAX_CONCURRENT_MESHES {
            active = cvar.wait(active).unwrap();
        }
        *active += 1;
        MeshPermit
    }
}

impl Drop for MeshPermit {
    fn drop(&mut self) {
        let (lock, cvar) = &ACTIVE_MESHES;
        let mut active = lock.lock().unwrap();
        *active -= 1;
        cvar.notify_one();
    }
}

struct MeshHandle {
    owner: PlasticOwner,
    threads: Vec<JoinHandle<std::io::Result<HashMap<u64, PlasticRealmSnapshot>>>>,
    dir: PathBuf,
    _permit: MeshPermit,
}

fn mesh_with_faults(faults: [Fault; 3]) -> MeshHandle {
    let permit = MeshPermit::acquire();
    let mut tag = [0u8; 8];
    OsEntropy::open().unwrap().fill(&mut tag);
    let hex: String = tag.iter().map(|b| format!("{b:02x}")).collect();
    let dir = std::env::temp_dir().join(format!("pmt-{}-{hex}", std::process::id()));
    std::fs::create_dir(&dir).unwrap();
    let threads = (0..3)
        .map(|i| {
            let d = dir.clone();
            let f = faults[i];
            std::thread::spawn(move || PlasticCustodian::start_with_fault(i, &d, f)?.serve_with_snapshot())
        })
        .collect();
    let owner = PlasticOwner::connect(&dir).unwrap();
    MeshHandle { owner, threads, dir, _permit: permit }
}

fn mesh() -> MeshHandle {
    mesh_with_faults([Fault::Honest; 3])
}

fn cleanup_dir(dir: &std::path::Path) {
    for i in 0..3 {
        for f in [format!("pm-peer{i}.sock"), format!("pm-owner{i}.sock")] {
            let _ = std::fs::remove_file(dir.join(f));
        }
    }
    let _ = std::fs::remove_dir(dir);
}

impl MeshHandle {
    fn close_with_snapshots(mut self) -> Vec<HashMap<u64, PlasticRealmSnapshot>> {
        self.owner.shutdown().unwrap();
        let snaps = self.threads.into_iter().map(|t| t.join().unwrap().unwrap()).collect();
        cleanup_dir(&self.dir);
        snaps
    }

    fn close(self) {
        let _ = self.close_with_snapshots();
    }

    fn abort_and_cleanup(self) {
        drop(self.owner);
        for t in self.threads {
            let _ = t.join();
        }
        cleanup_dir(&self.dir);
    }
}

/// Deterministic integer key with RMS ~32 (Irwin-Hall normal approximation), like the Bonsai keys.
fn key(label: &str) -> Vec<i64> {
    let mut h = TurboShake256::new(0x40);
    h.absorb(label.as_bytes());
    (0..DK)
        .map(|_| {
            let s: f64 = (0..12).map(|_| (h.squeeze_u64() >> 11) as f64 / (1u64 << 53) as f64).sum::<f64>() - 6.0;
            (s * 32.0).round().clamp(-127.0, 127.0) as i64
        })
        .collect()
}

struct Episodes {
    x: BTreeMap<u64, Vec<i64>>,
    t: BTreeMap<u64, Vec<i64>>,
}

fn episodes() -> Episodes {
    Episodes {
        x: (1..=8).map(|e| (e, key(&format!("prompt-{e}")))).collect(),
        t: (1..=8).map(|e| (e, key(&format!("target-{e}")))).collect(),
    }
}

fn cleartext_factors(ep: &Episodes, ids: &[u64]) -> (Vec<i64>, Vec<i64>) {
    let (mut au, mut av) = (vec![0i64; DK], vec![0i64; DK]);
    for e in ids {
        let s = reference_step(&ep.x[e], &ep.t[e]);
        for k in 0..DK {
            au[k] += s.u[k];
            av[k] += s.v[k];
        }
    }
    (au, av)
}

fn ingest_all(o: &mut PlasticOwner, realm: u64, ep: &Episodes, ids: &[u64]) {
    o.setup(realm).unwrap();
    for e in ids {
        let out = o.ingest(realm, *e, &IngestPayload::honest(&ep.x[e], &ep.t[e])).unwrap();
        let sum = out.verdict.expect("honest episode accepted");
        let s = reference_step(&ep.x[e], &ep.t[e]);
        assert_eq!(sum.n_x as i64, ep.x[e].iter().map(|v| v * v).sum::<i64>());
        assert_eq!(sum.n_u as i64, s.loss2);
        assert!(sum.loss2_after_num < sum.loss2_before_num, "step must reduce the loss");
        let back = EpisodeUpdateReceipt::from_dcbor(&out.receipt.to_dcbor()).expect("dcbor round trip");
        assert_eq!(back, out.receipt);
        assert_eq!(back.verify(), Ok(sum));
    }
}

fn argmax(s: &[Score]) -> usize {
    (0..s.len()).max_by_key(|&j| s[j].total()).unwrap()
}

fn recon_vec(a: &[u64], b: &[u64], c: &[u64]) -> Vec<i64> {
    (0..a.len()).map(|k| field::to_centered(field::add(field::add(a[k], b[k]), c[k]))).collect()
}

#[test]
fn reference_step_is_the_exact_vjp() {
    let (x, t) = (key("vjp-x"), key("vjp-t"));
    let s = reference_step(&x, &t);
    let loss2 = |w: &dyn Fn(usize, usize) -> i64| -> i64 {
        (0..DK)
            .map(|i| {
                let y = x[i] + (0..DK).map(|j| w(i, j) * x[j]).sum::<i64>();
                (y - t[i]) * (y - t[i])
            })
            .sum()
    };
    assert_eq!(loss2(&|_, _| 0), s.loss2);
    for &(i, j) in &[(0usize, 0usize), (3, 200), (255, 17), (128, 128)] {
        let l = loss2(&|a, b| (a == i && b == j) as i64);
        assert_eq!(l - s.loss2, 2 * s.grad_u[i] * s.grad_v[j] + x[j] * x[j]);
    }
    assert_eq!(s.u, s.grad_u.iter().map(|g| -g).collect::<Vec<_>>());
}

#[test]
fn dcbor_matches_dsig_field_vectors() {
    use Cbor::*;
    assert_eq!(encode_to_vec(&Uint(1_000_000)), [0x1a, 0x00, 0x0f, 0x42, 0x40]);
    assert_eq!(encode_to_vec(&Nint(999)), [0x39, 0x03, 0xe7]);
    let m = Cbor::sorted_map(vec![(Text(b"b".to_vec()), Array(vec![Uint(2), Uint(3)])), (Text(b"a".to_vec()), Uint(1))]).unwrap();
    assert_eq!(encode_to_vec(&m), [0xa2, 0x61, 0x61, 0x01, 0x61, 0x62, 0x82, 0x02, 0x03]);
    assert_eq!(decode(&encode_to_vec(&m)), Some(m));
    for bad in [&[0x18, 0x17][..], &[0xa2, 0x61, 0x62, 1, 0x61, 0x61, 2], &[0x9f, 1, 0xff], &[1, 0]] {
        assert_eq!(decode(bad), None);
    }
}

#[test]
fn revoke_matches_twin_world_and_forgets_only_the_target() {
    let ep = episodes();
    let all: Vec<u64> = (1..=8).collect();
    let seven: Vec<u64> = all.iter().copied().filter(|e| *e != 5).collect();
    let cands: Vec<Vec<i64>> = all.iter().map(|e| ep.t[e].clone()).collect();
    let mut m = mesh();
    let o = &mut m.owner;
    ingest_all(o, 10, &ep, &all);
    ingest_all(o, 11, &ep, &seven);

    let q5_before = o.query(10, &ep.x[&5], &cands).unwrap().expect("MAC check");
    let q3_before = o.query(10, &ep.x[&3], &cands).unwrap().expect("MAC check");
    assert_eq!(argmax(&q5_before), 4, "episode 5 target is top-1 on its trigger");
    assert_eq!(argmax(&q3_before), 2);

    let prev_commits = o.realm_state_commits(10).unwrap();
    let custodians = o.custodian_pks();
    let rv = o.revoke_episode(10, 5).unwrap();
    assert_eq!(rv.custodian_ok, [true; 3]);
    assert_eq!(rv.receipt.verify(&custodians, &prev_commits), Ok(()));
    assert_eq!(rv.receipt.to_core_bytes().len(), ERASURE_RECEIPT_CORE_BYTES);
    let bytes = rv.receipt.to_bytes();
    assert_eq!(bytes.len(), ERASURE_RECEIPT_BYTES);
    assert_eq!(ErasureReceipt::from_bytes(&bytes).as_ref(), Some(&rv.receipt));
    assert_eq!(ErasureReceipt::from_dcbor(&rv.receipt.to_dcbor()).as_ref(), Some(&rv.receipt));

    // Behaviour: exactly the twin's scores; episode 3 intact.
    let q5_after = o.query(10, &ep.x[&5], &cands).unwrap().expect("MAC check");
    let q3_after = o.query(10, &ep.x[&3], &cands).unwrap().expect("MAC check");
    let q5_twin = o.query(11, &ep.x[&5], &cands).unwrap().unwrap();
    let q3_twin = o.query(11, &ep.x[&3], &cands).unwrap().unwrap();
    assert_eq!(q5_after, q5_twin);
    assert_eq!(q3_after, q3_twin);
    let own5 = {
        let s = reference_step(&ep.x[&5], &ep.t[&5]);
        let tu: i64 = ep.t[&5].iter().zip(&s.u).map(|(a, b)| a * b).sum();
        let vx: i64 = s.v.iter().zip(&ep.x[&5]).map(|(a, b)| a * b).sum();
        tu * vx
    };
    assert_eq!(q5_before[4].memory - q5_after[4].memory, own5, "removed exactly episode 5's term");
    assert!(own5 > 4 * q5_before[4].base.abs(), "episode 5 strongly boosted its target");
    assert_ne!(argmax(&q5_after), 4);
    assert_eq!(argmax(&q3_after), 2);

    // Local post-shutdown snapshots confirm counterfactual state equivalence & share independence.
    let snaps = m.close_with_snapshots();
    let (au10, av10) = (
        recon_vec(&snaps[0][&10].agg_u, &snaps[1][&10].agg_u, &snaps[2][&10].agg_u),
        recon_vec(&snaps[0][&10].agg_v, &snaps[1][&10].agg_v, &snaps[2][&10].agg_v),
    );
    let (au11, av11) = (
        recon_vec(&snaps[0][&11].agg_u, &snaps[1][&11].agg_u, &snaps[2][&11].agg_u),
        recon_vec(&snaps[0][&11].agg_v, &snaps[1][&11].agg_v, &snaps[2][&11].agg_v),
    );
    let (clear_u, clear_v) = cleartext_factors(&ep, &seven);
    assert_eq!(au10, au11);
    assert_eq!(av10, av11);
    assert_eq!(au10, clear_u);
    assert_eq!(av10, clear_v);
    for i in 0..3 {
        assert!(!snaps[i][&10].table.contains_key(&5));
        assert_ne!(snaps[i][&10].agg_u, snaps[i][&11].agg_u);
    }
}

#[test]
fn rejects_erasure_receipt_zeros_and_every_byte_flip() {
    // Old 592 B and unattested 688 B wire blobs MUST be rejected by from_bytes, and all-zero 1072 B fails verify.
    assert!(ErasureReceipt::from_bytes(&[0u8; 592]).is_none());
    assert!(ErasureReceipt::from_bytes(&[0u8; ERASURE_RECEIPT_CORE_BYTES]).is_none());
    let zero_rc = ErasureReceipt::from_bytes(&[0u8; ERASURE_RECEIPT_BYTES]).unwrap();
    assert_eq!(zero_rc.verify_algebraic_core_only(), Err(ErasureReject::TranscriptBinding));

    let ep = episodes();
    let mut m = mesh();
    ingest_all(&mut m.owner, 20, &ep, &[1, 2, 5]);
    let prev_commits = m.owner.realm_state_commits(20).unwrap();
    let custodians = m.owner.custodian_pks();
    let rc = m.owner.revoke_episode(20, 5).unwrap().receipt;
    assert_eq!(rc.verify(&custodians, &prev_commits), Ok(()));

    let mut noncanonical_scalar = rc.clone();
    noncanonical_scalar.signatures[0][32..].fill(0xff);
    assert_eq!(noncanonical_scalar.verify(&custodians, &prev_commits), Err(ErasureReject::InvalidSignature));
    let mut small_order_key = rc.clone();
    let mut keys = custodians;
    keys[0] = [0; 32];
    keys[0][0] = 1;
    small_order_key.custodian_pks = keys;
    assert_eq!(small_order_key.verify(&keys, &prev_commits), Err(ErasureReject::InvalidSignature));

    // Perturbing pi (even with recomputed tags) hits ValueRelation / MacRelation / StateMacCheck.
    for (i, k, want) in [
        (0, 0, ErasureReject::ValueRelation),
        (1, 1, ErasureReject::MacRelation),
        (2, 3, ErasureReject::StateMacCheck),
    ] {
        let mut bad = rc.clone();
        bad.pi[i][k] = bad.pi[i][k].add(Ext5::ONE);
        for c in 0..3 {
            bad.transcript_tags[c] = erasure_transcript_tag(c, bad.realm, bad.target, &bad.prev_commits, &bad.commits, &bad.pi);
        }
        assert_eq!(bad.verify(&custodians, &prev_commits), Err(want));
    }

    // Flipping EVERY SINGLE BYTE across all 1,072 bytes of the attested receipt MUST be rejected.
    let bytes = rc.to_bytes();
    assert!(ErasureReceipt::from_bytes(&bytes[..bytes.len() - 1]).is_none());
    for pos in 0..bytes.len() {
        let mut flip = bytes.clone();
        flip[pos] ^= 1;
        let rejected = match ErasureReceipt::from_bytes(&flip) {
            None => true,
            Some(r) => r.verify(&custodians, &prev_commits).is_err(),
        };
        assert!(rejected, "byte offset {pos} of ErasureReceipt was ignored by verify()!");
    }
    m.close();
}

#[test]
fn damaged_attestation_preserves_the_head_and_retry_recovers_the_signed_transition() {
    use dark_pcg_custody::wire::Link;
    use std::os::unix::net::UnixStream;

    let mut m = mesh();
    ingest_all(&mut m.owner, 55, &episodes(), &[1]);
    let prior = m.owner.realm_state_commits(55);
    let (front, back) = UnixStream::pair().unwrap();
    let mut peer = std::mem::replace(&mut m.owner.links[0], Link::new(front));
    let relay = std::thread::spawn(move || {
        let mut proxy = Link::new(back);
        peer.send(&proxy.recv().unwrap()).unwrap();
        let mut response = peer.recv().unwrap();
        *response.last_mut().unwrap() ^= 1;
        proxy.send(&response).unwrap();
        peer
    });
    assert!(m.owner.revoke_episode(55, 1).is_err());
    assert_eq!(m.owner.realm_state_commits(55), prior);
    m.owner.links[0] = relay.join().unwrap();
    let receipt = m.owner.revoke_episode(55, 1).unwrap().receipt;
    receipt.verify(&m.owner.custodian_pks(), &prior.unwrap()).unwrap();
    assert_eq!(m.owner.realm_state_commits(55), Some(receipt.commits));
    // A duplicate cannot advance or roll back an already acknowledged transition.
    assert!(m.owner.revoke_episode(55, 1).is_err());
    assert_eq!(m.owner.realm_state_commits(55), Some(receipt.commits));

    let ep = episodes();
    let payload = IngestPayload::honest(&ep.x[&2], &ep.t[&2]);
    m.owner.ingest(55, 2, &payload).unwrap().verdict.unwrap();
    let head = m.owner.realm_state_commits(55).unwrap();
    assert!(m.owner.revoke_episode(55, 1).is_err());
    assert_eq!(m.owner.realm_state_commits(55), Some(head));
    let second = m.owner.revoke_episode(55, 2).unwrap().receipt;
    second.verify(&m.owner.custodian_pks(), &head).unwrap();
    m.close();
}

#[test]
fn refresh_accepts_full_width_remaining_episode_ids() {
    let ep = episodes();
    let mut m = mesh();
    ingest_all(&mut m.owner, 56, &ep, &[1]);
    let payload = IngestPayload::honest(&ep.x[&2], &ep.t[&2]);
    m.owner.ingest(56, u64::MAX, &payload).unwrap().verdict.unwrap();
    let prior = m.owner.realm_state_commits(56).unwrap();
    let rc = m.owner.revoke_episode(56, 1).unwrap().receipt;
    rc.verify(&m.owner.custodian_pks(), &prior).unwrap();
    m.close();
}

#[test]
fn rejects_offline_forged_zero_sum_erasure_receipt() {
    use ed25519_dalek::{Signer, SigningKey};

    let ep = episodes();
    let mut m = mesh();
    ingest_all(&mut m.owner, 25, &ep, &[1, 2, 3]);
    let real_prev = m.owner.realm_state_commits(25).unwrap();
    let real_custodians = m.owner.custodian_pks();

    // Offline adversary without custodian signing keys fabricates pi[2] = -(pi[0] + pi[1])
    // for k in {0, 1, 3}, non-zero pi[*][2], arbitrary distinct commits, and recomputes all tags.
    let fake_commits = [[0x11u8; 32], [0x22u8; 32], [0x33u8; 32]];
    let p0 = [
        Ext5([11, 22, 33, 44, 55]),
        Ext5([7, 8, 9, 10, 11]),
        Ext5([1, 2, 3, 4, 5]),
        Ext5([99, 98, 97, 96, 95]),
    ];
    let p1 = [
        Ext5([101, 202, 303, 404, 505]),
        Ext5([17, 18, 19, 20, 21]),
        Ext5([6, 7, 8, 9, 10]),
        Ext5([19, 29, 39, 49, 59]),
    ];
    let p2 = [
        Ext5::ZERO.sub(p0[0].add(p1[0])),
        Ext5::ZERO.sub(p0[1].add(p1[1])),
        Ext5::ONE,
        Ext5::ZERO.sub(p0[3].add(p1[3])),
    ];
    let fake_pi = [p0, p1, p2];
    let fake_tags: [[u8; 32]; 3] =
        std::array::from_fn(|i| erasure_transcript_tag(i, 25, 2, &real_prev, &fake_commits, &fake_pi));

    // Attacker even signs with 3 fresh attacker-controlled Ed25519 keys.
    let attacker_sks: [SigningKey; 3] = [
        SigningKey::from_bytes(&[0xA1u8; 32]),
        SigningKey::from_bytes(&[0xB2u8; 32]),
        SigningKey::from_bytes(&[0xC3u8; 32]),
    ];
    let attacker_pks: [[u8; 32]; 3] = std::array::from_fn(|i| attacker_sks[i].verifying_key().to_bytes());
    let mut forged = ErasureReceipt {
        realm: 25,
        target: 2,
        prev_commits: real_prev,
        commits: fake_commits,
        pi: fake_pi,
        transcript_tags: fake_tags,
        custodian_pks: attacker_pks,
        signatures: [[0u8; 64]; 3],
    };
    let digest = forged.attestation_digest();
    for i in 0..3 {
        forged.signatures[i] = attacker_sks[i].sign(&digest).to_bytes();
    }

    // Algebraic core alone cannot distinguish an offline zero-sum forgery!
    assert_eq!(forged.verify_algebraic_core_only(), Ok(()));
    // Full attested verification unconditionally rejects attacker-key forgery...
    assert_eq!(forged.verify(&real_custodians, &real_prev), Err(ErasureReject::CustodianMismatch));
    // ...and even when stamped with the real committee pubkeys, forged signatures fail strict Ed25519!
    forged.custodian_pks = real_custodians;
    assert_eq!(forged.verify(&real_custodians, &real_prev), Err(ErasureReject::InvalidSignature));

    // Real revocation passes against real_prev, but replaying against wrong/stale prev_commits fails.
    let real_rc = m.owner.revoke_episode(25, 2).unwrap().receipt;
    assert_eq!(real_rc.verify(&real_custodians, &real_prev), Ok(()));
    let wrong_prev = [[0xAA; 32], [0xBB; 32], [0xCC; 32]];
    assert_eq!(real_rc.verify(&real_custodians, &wrong_prev), Err(ErasureReject::PrevCommitMismatch));
    // Replaying with post-revocation commits as prev_commits also fails.
    assert_eq!(real_rc.verify(&real_custodians, &real_rc.commits), Err(ErasureReject::PrevCommitMismatch));
    m.close();
}

fn faulty_revocation(f: Fault) {
    let ep = episodes();
    let cands: Vec<Vec<i64>> = (1..=4).map(|e| ep.t[&e].clone()).collect();
    let mut m = mesh_with_faults([Fault::Honest, f, Fault::Honest]);
    let o = &mut m.owner;
    ingest_all(o, 30, &ep, &[1, 2, 3, 4]);
    assert!(o.query(30, &ep.x[&3], &cands).unwrap().is_some());
    let prev_commits = o.realm_state_commits(30).unwrap();
    let custodians = o.custodian_pks();
    let rv = o.revoke_episode(30, 3).unwrap();
    // Both the aggregate/table relation and the independent live-state MAC check fail.
    assert_eq!(rv.receipt.verify(&custodians, &prev_commits), Err(ErasureReject::ValueRelation), "{f:?}");
    assert_ne!(rv.receipt.pi[0][3].add(rv.receipt.pi[1][3]).add(rv.receipt.pi[2][3]), Ext5::ZERO);
    assert_eq!(rv.receipt.signatures[0], [0u8; 64]);
    assert_eq!(rv.receipt.signatures[2], [0u8; 64]);
    assert_eq!(rv.custodian_ok, [false; 3]);
    assert_eq!(o.realm_state_commits(30), Some(prev_commits));
    for snapshot in m.close_with_snapshots() {
        assert!(snapshot[&30].table.contains_key(&3), "failed revocation removed the live episode");
    }
}

#[test]
fn rejects_lazy_revocation_is_caught() {
    faulty_revocation(Fault::LazyRevocation);
}

#[test]
fn rejects_stale_share_replay_is_caught() {
    faulty_revocation(Fault::StaleReplay);
}

#[test]
fn rejects_rushing_forgery_is_caught() {
    let ep = episodes();
    let mut m = mesh_with_faults([Fault::Honest, Fault::RushingForgery, Fault::Honest]);
    ingest_all(&mut m.owner, 31, &ep, &[1, 2, 3]);
    assert!(m.owner.revoke_episode(31, 2).is_err(), "rushing party must be rejected by commit_reveal");
    m.abort_and_cleanup();
}

#[test]
fn rejects_tampered_query_score_is_caught() {
    let ep = episodes();
    let cands: Vec<Vec<i64>> = (1..=3).map(|e| ep.t[&e].clone()).collect();
    let mut m = mesh_with_faults([Fault::Honest, Fault::Honest, Fault::TamperQueryScore]);
    ingest_all(&mut m.owner, 32, &ep, &[1, 2, 3]);
    assert_eq!(m.owner.query(32, &ep.x[&2], &cands).unwrap(), None, "tampered query score must be rejected");
    m.close();
}

#[test]
fn rejects_removed_audit_and_fault_wire_opcodes_are_rejected() {
    for bad_op in [7u8, 8u8] {
        let mut m = mesh();
        m.owner.setup(33).unwrap();
        let mut frame = vec![bad_op];
        frame.extend_from_slice(&33u64.to_le_bytes());
        frame.push(1u8);
        for l in m.owner.links.iter_mut() {
            l.send(&frame).unwrap();
        }
        assert!(m.owner.links[0].recv().is_err(), "removed opcode {bad_op} must be rejected");
        m.abort_and_cleanup();
    }
}

#[test]
fn poisoned_updates_are_rejected_and_leave_state_untouched() {
    let ep = episodes();
    let mut m = mesh();
    let o = &mut m.owner;
    ingest_all(o, 40, &ep, &[1, 2]);
    let (x, t) = (ep.x[&3].clone(), ep.t[&3].clone());

    // (i) wraparound: plane 7 of x_0 carries 2^54 instead of a bit.
    let mut p = IngestPayload::honest(&x, &t);
    p.beta[7 * DK] = 1 << 54;
    let xf: Vec<u64> = (0..DK)
        .map(|k| {
            let mut v = field::from_i64(-OFFSET);
            for j in 0..BITS {
                v = field::add(v, field::mul(1 << j, p.beta[j * DK + k]));
            }
            v
        })
        .collect();
    p.u = (0..DK).map(|k| field::sub(field::from_i64(t[k]), xf[k])).collect();
    p.v = xf;
    assert_eq!(o.ingest(40, 3, &p).unwrap().verdict, Err(IngestReject::NotBits));

    // (ii) magnitude explosion within 8 bits: saturated key, |x|^2 = 256 * 127^2 >= 2 STEP_DEN.
    let xs = vec![127i64; DK];
    assert_eq!(o.ingest(40, 4, &IngestPayload::honest(&xs, &t)).unwrap().verdict, Err(IngestReject::LossNotReduced));

    // (iii) rank-1 factor scaled 1000x away from the gradient it claims.
    let mut p = IngestPayload::honest(&x, &t);
    p.u.iter_mut().for_each(|v| *v = field::mul(*v, 1000));
    assert_eq!(o.ingest(40, 5, &p).unwrap().verdict, Err(IngestReject::NotGradientStep));

    // (iv) single off-by-one coordinate in v factor.
    let mut p = IngestPayload::honest(&x, &t);
    p.v[77] = field::add(p.v[77], 1);
    assert_eq!(o.ingest(40, 6, &p).unwrap().verdict, Err(IngestReject::NotGradientStep));

    // Honest episode still accepted afterwards; receipt tampering is detected.
    let ok = o.ingest(40, 7, &IngestPayload::honest(&x, &t)).unwrap();
    assert!(ok.verdict.is_ok());
    let mut bad = ok.receipt.clone();
    bad.parts[2].n_x = field::add(bad.parts[2].n_x, 3 * STEP_DEN);
    assert_eq!(bad.verify(), Err(IngestReject::Inconsistent));
    let mut bad = ok.receipt.clone();
    bad.parts[0].zero = field::add(bad.parts[0].zero, 1);
    assert_eq!(bad.verify(), Err(IngestReject::Inconsistent));
    let mut bad = ok.receipt.clone();
    for p in bad.parts.iter_mut() {
        p.reject = Some(IngestReject::NotBits);
    }
    bad.parts[1].zero = field::add(bad.parts[1].zero, 9);
    assert_eq!(bad.verify(), Err(IngestReject::NotBits));
    let mut enc = ok.receipt.to_dcbor();
    let last = enc.len() - 1;
    enc[last] ^= 0x40;
    assert!(EpisodeUpdateReceipt::from_dcbor(&enc).is_none_or(|r| r != ok.receipt));

    let snaps = m.close_with_snapshots();
    assert_eq!(snaps[0][&40].table.keys().copied().collect::<Vec<_>>(), vec![1, 2, 7]);
}

#[test]
fn two_corrupt_pre_and_post_snapshots_cannot_reconstruct_erased_episode() {
    use ed25519_dalek::SigningKey;

    let ep = episodes();
    let cands: Vec<Vec<i64>> = (1..=8).map(|e| ep.t[&e].clone()).collect();

    for (realm, ids) in [(70u64, &[5u64][..]), (71u64, &[2u64, 5, 7][..])] {
        let _permit = MeshPermit::acquire();
        let mut rng = OsEntropy::open().unwrap();
        let keys: [SigningKey; 3] = std::array::from_fn(|_| SigningKey::from_bytes(&rng.seed32()));
        let pks: [[u8; 32]; 3] = std::array::from_fn(|i| keys[i].verifying_key().to_bytes());
        let context = [0x5Au8; 32];
        let checkpoint = [0xC3u8; 32];
        let mut states: [PlasticCustodianState; 3] =
            std::array::from_fn(|i| PlasticCustodianState::new(pks[i], i, realm, context, checkpoint));

        // Session 1: setup + ingest over UnixStream mesh, then shut down to inspect pre-erasure RAM states.
        let mut tag1 = [0u8; 8];
        rng.fill(&mut tag1);
        let hex1: String = tag1.iter().map(|b| format!("{b:02x}")).collect();
        let dir1 = std::env::temp_dir().join(format!("pmt-s1-{}-{hex1}", std::process::id()));
        std::fs::create_dir(&dir1).unwrap();
        let pre_commits = std::thread::scope(|sc| {
            let mut handles = Vec::new();
            for (i, st) in states.iter_mut().enumerate() {
                let d = dir1.clone();
                let sk = keys[i].clone();
                handles.push(sc.spawn(move || {
                    PlasticCustodian::start_with_key_and_fault(i, &d, sk, Fault::Honest)?
                        .serve_with_state(st, context)
                }));
            }
            let mut owner = PlasticOwner::connect_pinned(&dir1, pks).unwrap();
            ingest_all(&mut owner, realm, &ep, ids);
            let heads = owner.realm_state_commits(realm).unwrap();
            owner.shutdown().unwrap();
            for h in handles {
                h.join().unwrap().unwrap();
            }
            heads
        });
        cleanup_dir(&dir1);

        let pre_snaps: [PlasticRealmSnapshot; 3] =
            std::array::from_fn(|i| states[i].realm_snapshot(realm).expect("pre-erasure realm state"));

        let s5 = reference_step(&ep.x[&5], &ep.t[&5]);
        let target_u_fp: Vec<u64> = s5.u.iter().map(|&v| field::from_i64(v)).collect();
        let target_v_fp: Vec<u64> = s5.v.iter().map(|&v| field::from_i64(v)).collect();
        assert_eq!(
            recon_vec(&pre_snaps[0].table[&5].0, &pre_snaps[1].table[&5].0, &pre_snaps[2].table[&5].0),
            s5.u
        );
        assert_eq!(
            recon_vec(&pre_snaps[0].table[&5].1, &pre_snaps[1].table[&5].1, &pre_snaps[2].table[&5].1),
            s5.v
        );

        // Session 2: re-attach transport to operator states, revoke episode 5, verify receipt & query, shut down.
        let mut tag2 = [0u8; 8];
        rng.fill(&mut tag2);
        let hex2: String = tag2.iter().map(|b| format!("{b:02x}")).collect();
        let dir2 = std::env::temp_dir().join(format!("pmt-s2-{}-{hex2}", std::process::id()));
        std::fs::create_dir(&dir2).unwrap();
        std::thread::scope(|sc| {
            let mut handles = Vec::new();
            for (i, st) in states.iter_mut().enumerate() {
                let d = dir2.clone();
                let sk = keys[i].clone();
                handles.push(sc.spawn(move || {
                    PlasticCustodian::start_with_key_and_fault(i, &d, sk, Fault::Honest)?
                        .serve_with_state(st, context)
                }));
            }
            let mut owner = PlasticOwner::connect_pinned(&dir2, pks).unwrap();
            owner.track_realm(realm, pre_commits).unwrap();
            let rv = owner.revoke_episode(realm, 5).unwrap();
            assert_eq!(rv.custodian_ok, [true; 3]);
            assert_eq!(rv.receipt.verify(&pks, &pre_commits), Ok(()));
            let scores_after = owner.query(realm, &ep.x[&5], &cands).unwrap().expect("post-revoke query");
            if ids.len() == 1 {
                assert!(scores_after.iter().all(|s| s.memory == 0), "single erased episode leaves zero memory");
            }
            owner.shutdown().unwrap();
            for h in handles {
                h.join().unwrap().unwrap();
            }
        });
        cleanup_dir(&dir2);

        let post_snaps: [PlasticRealmSnapshot; 3] =
            std::array::from_fn(|i| states[i].realm_snapshot(realm).expect("post-erasure realm state"));
        for snap in &post_snaps {
            assert!(!snap.table.contains_key(&5), "erased episode must be absent from post-erasure table");
        }
        let remaining: Vec<u64> = ids.iter().copied().filter(|&e| e != 5).collect();
        let (want_au, want_av) = cleartext_factors(&ep, &remaining);
        assert_eq!(recon_vec(&post_snaps[0].agg_u, &post_snaps[1].agg_u, &post_snaps[2].agg_u), want_au);
        assert_eq!(recon_vec(&post_snaps[0].agg_v, &post_snaps[1].agg_v, &post_snaps[2].agg_v), want_av);

        // Extract realized refresh shares rho_i = post_agg_i - (pre_agg_i - pre_tgt_i) and verify zero-sum.
        let rho_u: [Vec<u64>; 3] = std::array::from_fn(|i| {
            (0..DK)
                .map(|k| field::sub(post_snaps[i].agg_u[k], field::sub(pre_snaps[i].agg_u[k], pre_snaps[i].table[&5].0[k])))
                .collect()
        });
        let rho_v: [Vec<u64>; 3] = std::array::from_fn(|i| {
            (0..DK)
                .map(|k| field::sub(post_snaps[i].agg_v[k], field::sub(pre_snaps[i].agg_v[k], pre_snaps[i].table[&5].1[k])))
                .collect()
        });
        for k in 0..DK {
            assert_eq!(field::add(field::add(rho_u[0][k], rho_u[1][k]), rho_u[2][k]), 0);
            assert_eq!(field::add(field::add(rho_v[0][k], rho_v[1][k]), rho_v[2][k]), 0);
        }

        // Check every 2-corrupt subset {(1, 2), (0, 2), (0, 1)} against arbitrary counterfactual episodes.
        let s8 = reference_step(&ep.x[&8], &ep.t[&8]);
        let counterfactuals: [(Vec<u64>, Vec<u64>); 3] = [
            (vec![0u64; DK], vec![0u64; DK]),
            (
                s5.u.iter().map(|&v| field::from_i64(-v)).collect(),
                s5.v.iter().map(|&v| field::from_i64(-v)).collect(),
            ),
            (
                s8.u.iter().map(|&v| field::from_i64(v)).collect(),
                s8.v.iter().map(|&v| field::from_i64(v)).collect(),
            ),
        ];

        for (honest, c1, c2) in [(0usize, 1usize, 2usize), (1, 0, 2), (2, 0, 1)] {
            let sum_2_u: Vec<u64> = (0..DK)
                .map(|k| field::add(pre_snaps[c1].table[&5].0[k], pre_snaps[c2].table[&5].0[k]))
                .collect();
            let sum_2_v: Vec<u64> = (0..DK)
                .map(|k| field::add(pre_snaps[c1].table[&5].1[k], pre_snaps[c2].table[&5].1[k]))
                .collect();
            assert_ne!(sum_2_u, target_u_fp, "2 corrupt shares must not reconstruct u");
            assert_ne!(sum_2_v, target_v_fp, "2 corrupt shares must not reconstruct v");

            for (cf_u, cf_v) in &counterfactuals {
                // Shift ONLY the unobserved honest custodian's pre-erasure share by (u' - u, v' - v).
                let cf_u_h: Vec<u64> = (0..DK)
                    .map(|k| field::add(pre_snaps[honest].table[&5].0[k], field::sub(cf_u[k], target_u_fp[k])))
                    .collect();
                let cf_v_h: Vec<u64> = (0..DK)
                    .map(|k| field::add(pre_snaps[honest].table[&5].1[k], field::sub(cf_v[k], target_v_fp[k])))
                    .collect();
                let cf_agg_u_h: Vec<u64> = (0..DK)
                    .map(|k| field::add(pre_snaps[honest].agg_u[k], field::sub(cf_u[k], target_u_fp[k])))
                    .collect();
                let cf_agg_v_h: Vec<u64> = (0..DK)
                    .map(|k| field::add(pre_snaps[honest].agg_v[k], field::sub(cf_v[k], target_v_fp[k])))
                    .collect();

                for k in 0..DK {
                    // Counterfactual shares validly reconstruct (u', v') with the exact same 2 corrupt pre-erasure shares.
                    assert_eq!(field::add(cf_u_h[k], sum_2_u[k]), cf_u[k]);
                    assert_eq!(field::add(cf_v_h[k], sum_2_v[k]), cf_v[k]);
                    // And produce the exact same post-erasure share on the honest custodian (and all 3 custodians)!
                    let cf_post_u_h = field::add(field::sub(cf_agg_u_h[k], cf_u_h[k]), rho_u[honest][k]);
                    let cf_post_v_h = field::add(field::sub(cf_agg_v_h[k], cf_v_h[k]), rho_v[honest][k]);
                    assert_eq!(cf_post_u_h, post_snaps[honest].agg_u[k]);
                    assert_eq!(cf_post_v_h, post_snaps[honest].agg_v[k]);
                }
            }
        }
    }
}

#[test]
fn two_corrupt_lazy_or_stale_custodians_still_caught_by_independent_alpha() {
    let ep = episodes();
    let cands: Vec<Vec<i64>> = (1..=4).map(|e| ep.t[&e].clone()).collect();

    for (realm, honest_id, faults) in [
        (80u64, 0usize, [Fault::Honest, Fault::LazyRevocation, Fault::LazyRevocation]),
        (81u64, 1usize, [Fault::StaleReplay, Fault::Honest, Fault::StaleReplay]),
    ] {
        let mut m = mesh_with_faults(faults);
        let o = &mut m.owner;
        ingest_all(o, realm, &ep, &[1, 2, 3, 4]);
        assert!(o.query(realm, &ep.x[&3], &cands).unwrap().is_some());
        let prev_commits = o.realm_state_commits(realm).unwrap();
        let custodians = o.custodian_pks();

        let rv = o.revoke_episode(realm, 3).unwrap();
        assert_eq!(rv.receipt.verify(&custodians, &prev_commits), Err(ErasureReject::ValueRelation), "{faults:?}");
        // Even with two colluding faulty custodians, the lone honest custodian's independent alpha_h
        // causes the live-state SPDZ MAC check (pi[*][3]) to reject deterministically.
        assert_ne!(
            rv.receipt.pi[0][3].add(rv.receipt.pi[1][3]).add(rv.receipt.pi[2][3]),
            Ext5::ZERO,
            "2-corrupt {faults:?} must fail live-state SPDZ MAC check"
        );
        assert_eq!(rv.receipt.signatures[honest_id], [0u8; 64], "honest custodian must refuse to sign");
        assert_eq!(rv.custodian_ok, [false; 3]);
        assert_eq!(o.realm_state_commits(realm), Some(prev_commits));
        for snapshot in m.close_with_snapshots() {
            assert!(snapshot[&realm].table.contains_key(&3), "failed 2-corrupt revocation must roll back");
        }
    }
}
