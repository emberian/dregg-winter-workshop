// SPDX-License-Identifier: AGPL-3.0-or-later
//! Plastic-memory mesh: three custodian threads over real `UnixStream` sockets, one owner.

use std::collections::{BTreeMap, HashMap};
use std::path::PathBuf;
use std::thread::JoinHandle;

use dark_pcg_custody::dcbor::{decode, encode_to_vec, Cbor};
use dark_pcg_custody::entropy::OsEntropy;
use dark_pcg_custody::field::{self, Ext5};
use dark_pcg_custody::turboshake::TurboShake256;
use dark_pcg_custody::ole::kos_check_failure;
use dark_pcg_custody::erasure_attestation::*;

/// Settlement scope the test revocations are attested for.
const SCOPE: ErasureScope = ErasureScope { program: [0x43; 32], job_id: 42 };

fn assert_poisoned<T>(result: std::io::Result<T>, realm: u64) {
    let err = result.err().expect("command on a destroyed realm must fail");
    assert_eq!(realm_poisoned(&err), Some(RealmPoisoned { realm }), "{err}");
}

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
    n_custodians: usize,
    _permit: MeshPermit,
}

fn mesh_with_faults_n(faults: &[Fault]) -> MeshHandle {
    let n = faults.len();
    let permit = MeshPermit::acquire();
    let mut tag = [0u8; 8];
    OsEntropy::open().unwrap().fill(&mut tag);
    let hex: String = tag.iter().map(|b| format!("{b:02x}")).collect();
    let dir = std::env::temp_dir().join(format!("pmt-{}-{hex}", std::process::id()));
    std::fs::create_dir(&dir).unwrap();
    let threads = (0..n)
        .map(|i| {
            let d = dir.clone();
            let f = faults[i];
            std::thread::spawn(move || PlasticCustodian::start_n_with_fault(i, n, &d, f)?.serve_with_snapshot())
        })
        .collect();
    let owner = PlasticOwner::connect_n(n, &dir).unwrap();
    MeshHandle { owner, threads, dir, n_custodians: n, _permit: permit }
}

fn mesh_with_faults(faults: [Fault; 3]) -> MeshHandle {
    mesh_with_faults_n(&faults)
}

fn mesh() -> MeshHandle {
    mesh_with_faults([Fault::Honest; 3])
}

fn cleanup_dir_n(dir: &std::path::Path, n_custodians: usize) {
    for i in 0..n_custodians {
        for f in [format!("pm-peer{i}.sock"), format!("pm-owner{i}.sock")] {
            let _ = std::fs::remove_file(dir.join(f));
        }
    }
    let _ = std::fs::remove_dir(dir);
}

fn cleanup_dir(dir: &std::path::Path) {
    cleanup_dir_n(dir, 3);
}

impl MeshHandle {
    fn close_with_snapshots(mut self) -> Vec<HashMap<u64, PlasticRealmSnapshot>> {
        self.owner.shutdown().unwrap();
        let snaps = self.threads.into_iter().map(|t| t.join().unwrap().unwrap()).collect();
        cleanup_dir_n(&self.dir, self.n_custodians);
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
        cleanup_dir_n(&self.dir, self.n_custodians);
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

fn recon_vec_n(parts: &[&[u64]]) -> Vec<i64> {
    let len = parts[0].len();
    (0..len)
        .map(|k| field::to_centered(parts.iter().fold(0u64, |acc, p| field::add(acc, p[k]))))
        .collect()
}

fn recon_vec(a: &[u64], b: &[u64], c: &[u64]) -> Vec<i64> {
    recon_vec_n(&[a, b, c])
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
    let rv = o.revoke_episode(10, 5, &SCOPE).unwrap();
    assert_eq!(rv.custodian_ok, [true; 3]);
    assert_eq!(rv.receipt.verify(&SCOPE, &custodians, &prev_commits), Ok(()));
    assert_eq!(rv.receipt.to_core_bytes().len(), erasure_receipt_core_bytes(3));
    let bytes = rv.receipt.to_bytes();
    assert_eq!(bytes.len(), erasure_receipt_bytes(3));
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
    // Legacy 3-custodian blobs (592 B, 688 B core, 1,072 B attested), unattested cores, and N = 0
    // headers MUST be rejected by from_bytes; an all-zero N = 3 receipt fails verify.
    for legacy in [592usize, 688, 1_072, erasure_receipt_core_bytes(3), erasure_receipt_bytes(3)] {
        assert!(ErasureReceipt::from_bytes(&vec![0u8; legacy]).is_none(), "{legacy} B");
    }
    let mut zero = vec![0u8; erasure_receipt_bytes(3)];
    zero[16] = 3;
    let zero_rc = ErasureReceipt::from_bytes(&zero).unwrap();
    assert_eq!(zero_rc.verify_algebraic_core_only(), Err(ErasureReject::TranscriptBinding));

    let ep = episodes();
    let mut m = mesh();
    ingest_all(&mut m.owner, 20, &ep, &[1, 2, 5]);
    let prev_commits = m.owner.realm_state_commits(20).unwrap();
    let custodians = m.owner.custodian_pks();
    let rc = m.owner.revoke_episode(20, 5, &SCOPE).unwrap().receipt;
    assert_eq!(rc.verify(&SCOPE, &custodians, &prev_commits), Ok(()));

    let mut noncanonical_scalar = rc.clone();
    noncanonical_scalar.signatures[0][SIGNATURE_LEN / 2..].fill(0xff);
    assert_eq!(noncanonical_scalar.verify(&SCOPE, &custodians, &prev_commits), Err(ErasureReject::InvalidSignature));
    let mut small_order_key = rc.clone();
    let mut keys = custodians.clone();
    keys[0] = [0; PUBLIC_KEY_LEN];
    keys[0][0] = 1;
    small_order_key.custodian_pks = keys.clone();
    // The Ed448 identity point is small-order: a committee containing it is rejected outright.
    assert_eq!(small_order_key.verify(&SCOPE, &keys, &prev_commits), Err(ErasureReject::CustodianMismatch));

    // Perturbing pi (even with recomputed tags) hits ValueRelation / MacRelation / StateMacCheck.
    for (i, k, want) in [
        (0, 0, ErasureReject::ValueRelation),
        (1, 1, ErasureReject::MacRelation),
        (2, 3, ErasureReject::StateMacCheck),
    ] {
        let mut bad = rc.clone();
        bad.pi[i][k] += Ext5::ONE;
        for c in 0..3 {
            bad.transcript_tags[c] = erasure_transcript_tag(c, bad.realm, bad.target, &bad.prev_commits, &bad.commits, &bad.pi);
        }
        assert_eq!(bad.verify(&SCOPE, &custodians, &prev_commits), Err(want));
    }

    // Flipping EVERY SINGLE BYTE of the attested receipt MUST be rejected.
    let bytes = rc.to_bytes();
    assert!(ErasureReceipt::from_bytes(&bytes[..bytes.len() - 1]).is_none());
    for pos in 0..bytes.len() {
        let mut flip = bytes.clone();
        flip[pos] ^= 1;
        let rejected = match ErasureReceipt::from_bytes(&flip) {
            None => true,
            Some(r) => r.verify(&SCOPE, &custodians, &prev_commits).is_err(),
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
    assert!(m.owner.revoke_episode(55, 1, &SCOPE).is_err());
    assert_eq!(m.owner.realm_state_commits(55), prior);
    m.owner.links[0] = relay.join().unwrap();
    let receipt = m.owner.revoke_episode(55, 1, &SCOPE).unwrap().receipt;
    receipt.verify(&SCOPE, &m.owner.custodian_pks(), &prior.unwrap()).unwrap();
    assert_eq!(m.owner.realm_state_commits(55).map(|c| c.to_vec()), Some(receipt.commits.clone()));
    // A duplicate cannot advance or roll back an already acknowledged transition.
    assert!(m.owner.revoke_episode(55, 1, &SCOPE).is_err());
    assert_eq!(m.owner.realm_state_commits(55).map(|c| c.to_vec()), Some(receipt.commits.clone()));

    let ep = episodes();
    let payload = IngestPayload::honest(&ep.x[&2], &ep.t[&2]);
    m.owner.ingest(55, 2, &payload).unwrap().verdict.unwrap();
    let head = m.owner.realm_state_commits(55).unwrap();
    assert!(m.owner.revoke_episode(55, 1, &SCOPE).is_err());
    assert_eq!(m.owner.realm_state_commits(55), Some(head.clone()));
    let second = m.owner.revoke_episode(55, 2, &SCOPE).unwrap().receipt;
    second.verify(&SCOPE, &m.owner.custodian_pks(), &head).unwrap();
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
    let rc = m.owner.revoke_episode(56, 1, &SCOPE).unwrap().receipt;
    rc.verify(&SCOPE, &m.owner.custodian_pks(), &prior).unwrap();
    m.close();
}

#[test]
fn rejects_offline_forged_zero_sum_erasure_receipt() {
    let ep = episodes();
    let mut m = mesh();
    ingest_all(&mut m.owner, 25, &ep, &[1, 2, 3]);
    let real_prev = m.owner.realm_state_commits(25).unwrap();
    let real_custodians = m.owner.custodian_pks();

    // Offline adversary without custodian signing keys fabricates pi[2] = -(pi[0] + pi[1])
    // for k in {0, 1, 3}, non-zero pi[*][2], arbitrary distinct commits, and recomputes all tags.
    let fake_commits = [[0x11u8; 32], [0x22u8; 32], [0x33u8; 32]];
    let p0 = [
        Ext5::from_u64s([11, 22, 33, 44, 55]),
        Ext5::from_u64s([7, 8, 9, 10, 11]),
        Ext5::from_u64s([1, 2, 3, 4, 5]),
        Ext5::from_u64s([99, 98, 97, 96, 95]),
    ];
    let p1 = [
        Ext5::from_u64s([101, 202, 303, 404, 505]),
        Ext5::from_u64s([17, 18, 19, 20, 21]),
        Ext5::from_u64s([6, 7, 8, 9, 10]),
        Ext5::from_u64s([19, 29, 39, 49, 59]),
    ];
    let p2 = [
        -(p0[0] + p1[0]),
        -(p0[1] + p1[1]),
        Ext5::ONE,
        -(p0[3] + p1[3]),
    ];
    let fake_pi = [p0, p1, p2];
    let fake_tags: [[u8; 32]; 3] =
        std::array::from_fn(|i| erasure_transcript_tag(i, 25, 2, &real_prev, &fake_commits, &fake_pi));

    // Attacker even signs with 3 fresh attacker-controlled Ed448 keys.
    let attacker_sks = [0xA1u8, 0xB2, 0xC3].map(|b| Ed448SigningKey::from_seed([b; SECRET_KEY_LEN]));
    let attacker_pks: Vec<CustodianPk> = attacker_sks.iter().map(|k| k.verifying_key().0).collect();
    let mut forged = ErasureReceipt {
        realm: 25,
        target: 2,
        prev_commits: real_prev.to_vec(),
        commits: fake_commits.to_vec(),
        pi: fake_pi.to_vec(),
        transcript_tags: fake_tags.to_vec(),
        custodian_pks: attacker_pks,
        signatures: vec![[0u8; SIGNATURE_LEN]; 3],
    };
    let digest = forged.attestation_digest(&SCOPE);
    for i in 0..3 {
        forged.signatures[i] = erasure_sign(&attacker_sks[i], &digest);
    }

    // Algebraic core alone cannot distinguish an offline zero-sum forgery!
    assert_eq!(forged.verify_algebraic_core_only(), Ok(()));
    // Full attested verification unconditionally rejects attacker-key forgery...
    assert_eq!(forged.verify(&SCOPE, &real_custodians, &real_prev), Err(ErasureReject::CustodianMismatch));
    // ...and even when stamped with the real committee pubkeys, forged signatures fail strict Ed448!
    forged.custodian_pks = real_custodians.to_vec();
    assert_eq!(forged.verify(&SCOPE, &real_custodians, &real_prev), Err(ErasureReject::InvalidSignature));

    // Real revocation passes against real_prev, but replaying against wrong/stale prev_commits fails.
    let real_rc = m.owner.revoke_episode(25, 2, &SCOPE).unwrap().receipt;
    assert_eq!(real_rc.verify(&SCOPE, &real_custodians, &real_prev), Ok(()));
    let wrong_prev = [[0xAA; 32], [0xBB; 32], [0xCC; 32]];
    assert_eq!(real_rc.verify(&SCOPE, &real_custodians, &wrong_prev), Err(ErasureReject::PrevCommitMismatch));
    // Replaying with post-revocation commits as prev_commits also fails.
    assert_eq!(real_rc.verify(&SCOPE, &real_custodians, &real_rc.commits), Err(ErasureReject::PrevCommitMismatch));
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
    let rv = o.revoke_episode(30, 3, &SCOPE).unwrap();
    // Both the aggregate/table relation and the independent live-state MAC check fail.
    assert_eq!(rv.receipt.verify(&SCOPE, &custodians, &prev_commits), Err(ErasureReject::ValueRelation), "{f:?}");
    assert_ne!(rv.receipt.pi[0][3] + rv.receipt.pi[1][3] + rv.receipt.pi[2][3], Ext5::ZERO);
    assert_eq!(rv.receipt.signatures[0], [0u8; SIGNATURE_LEN]);
    assert_eq!(rv.receipt.signatures[2], [0u8; SIGNATURE_LEN]);
    assert_eq!(rv.custodian_ok, [false; 3]);
    assert_eq!(o.realm_state_commits(30), Some(prev_commits));
    // The rejected revocation destroyed the realm on every custodian. Nothing can be retried
    // against the same keys, and the custodians keep serving.
    assert_poisoned(o.revoke_episode(30, 3, &SCOPE), 30);
    assert_poisoned(o.query(30, &ep.x[&3], &cands), 30);
    assert_poisoned(o.ingest(30, 9, &IngestPayload::honest(&ep.x[&5], &ep.t[&5])), 30);
    assert_poisoned(o.setup(30), 30);
    ingest_all(o, 300, &ep, &[1]);
    for snapshot in m.close_with_snapshots() {
        assert!(!snapshot.contains_key(&30), "a rejected revocation must destroy the realm");
        assert!(snapshot[&300].table.contains_key(&1));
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
    assert!(m.owner.revoke_episode(31, 2, &SCOPE).is_err(), "rushing party must be rejected by commit_reveal");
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
    bad.parts[0].zero = bad.parts[0].zero.add(field::Ext3::from_base(1));
    assert_eq!(bad.verify(), Err(IngestReject::Inconsistent));
    let mut bad = ok.receipt.clone();
    for p in bad.parts.iter_mut() {
        p.reject = Some(IngestReject::NotBits);
    }
    bad.parts[1].zero = bad.parts[1].zero.add(field::Ext3::from_base(9));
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
    let ep = episodes();
    let cands: Vec<Vec<i64>> = (1..=8).map(|e| ep.t[&e].clone()).collect();

    for (realm, ids) in [(70u64, &[5u64][..]), (71u64, &[2u64, 5, 7][..])] {
        let _permit = MeshPermit::acquire();
        let mut rng = OsEntropy::open().unwrap();
        let seeds = custodian_seeds(&mut rng);
        let pks = custodian_pks_of(&seeds);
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
                let sk = Ed448SigningKey::from_seed(seeds[i]);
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
                let sk = Ed448SigningKey::from_seed(seeds[i]);
                handles.push(sc.spawn(move || {
                    PlasticCustodian::start_with_key_and_fault(i, &d, sk, Fault::Honest)?
                        .serve_with_state(st, context)
                }));
            }
            let mut owner = PlasticOwner::connect_pinned(&dir2, pks).unwrap();
            owner.track_realm(realm, &pre_commits).unwrap();
            let rv = owner.revoke_episode(realm, 5, &SCOPE).unwrap();
            assert_eq!(rv.custodian_ok, [true; 3]);
            assert_eq!(rv.receipt.verify(&SCOPE, &pks, &pre_commits), Ok(()));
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

        let rv = o.revoke_episode(realm, 3, &SCOPE).unwrap();
        assert_eq!(rv.receipt.verify(&SCOPE, &custodians, &prev_commits), Err(ErasureReject::ValueRelation), "{faults:?}");
        // Even with two colluding faulty custodians, the lone honest custodian's independent alpha_h
        // causes the live-state SPDZ MAC check (pi[*][3]) to reject deterministically.
        assert_ne!(
            rv.receipt.pi[0][3] + rv.receipt.pi[1][3] + rv.receipt.pi[2][3],
            Ext5::ZERO,
            "2-corrupt {faults:?} must fail live-state SPDZ MAC check"
        );
        assert_eq!(rv.receipt.signatures[honest_id], [0u8; SIGNATURE_LEN], "honest custodian must refuse to sign");
        assert_eq!(rv.custodian_ok, [false; 3]);
        assert_eq!(o.realm_state_commits(realm), Some(prev_commits));
        assert_poisoned(o.query(realm, &ep.x[&3], &cands), realm);
        for snapshot in m.close_with_snapshots() {
            assert!(!snapshot.contains_key(&realm), "a rejected 2-corrupt revocation must destroy the realm");
        }
    }
}

/// Three custodians bound to persistent operator states, one owner, one transport session.
fn stateful_session<T>(
    states: &mut [PlasticCustodianState; 3],
    seeds: &[[u8; SECRET_KEY_LEN]; 3],
    context: [u8; 32],
    faults: [Fault; 3],
    drive: impl FnOnce(&mut PlasticOwner) -> T,
) -> (T, Vec<std::io::Result<()>>) {
    let mut tag = [0u8; 8];
    OsEntropy::open().unwrap().fill(&mut tag);
    let hex: String = tag.iter().map(|b| format!("{b:02x}")).collect();
    let dir = std::env::temp_dir().join(format!("pmt-st-{}-{hex}", std::process::id()));
    std::fs::create_dir(&dir).unwrap();
    let pks = custodian_pks_of(seeds);
    let out = std::thread::scope(|sc| {
        let mut handles = Vec::new();
        for (i, st) in states.iter_mut().enumerate() {
            let (d, sk, fault) = (dir.clone(), Ed448SigningKey::from_seed(seeds[i]), faults[i]);
            handles.push(sc.spawn(move || {
                PlasticCustodian::start_with_key_and_fault(i, &d, sk, fault)?.serve_with_state(st, context)
            }));
        }
        let mut owner = PlasticOwner::connect_pinned(&dir, pks).unwrap();
        let out = drive(&mut owner);
        let _ = owner.shutdown();
        drop(owner);
        (out, handles.into_iter().map(|h| h.join().unwrap()).collect())
    });
    cleanup_dir(&dir);
    out
}

#[test]
fn rejects_inconsistent_choice_bits_and_destroys_the_realm_for_good() {
    let _permit = MeshPermit::acquire();
    let ep = episodes();
    let realm = 90u64;
    let mut rng = OsEntropy::open().unwrap();
    let seeds = custodian_seeds(&mut rng);
    let pks = custodian_pks_of(&seeds);
    let context = [0x5Au8; 32];
    let mut states: [PlasticCustodianState; 3] =
        std::array::from_fn(|i| PlasticCustodianState::new(pks[i], i, realm, context, [0xC3; 32]));

    // Custodian 1 sends OT-extension messages whose row 0 disagrees across 64 columns. Each
    // honest sender accepts that only if its `delta` is zero on all 64 (probability 2^-64).
    let faults = [Fault::Honest, Fault::InconsistentChoiceColumns(u128::MAX >> 64), Fault::Honest];
    let (heads, served) = stateful_session(&mut states, &seeds, context, faults, |owner| {
        owner.setup(realm).unwrap();
        let heads = owner.realm_state_commits(realm).unwrap();
        let payload = IngestPayload::honest(&ep.x[&1], &ep.t[&1]);
        assert!(owner.ingest(realm, 1, &payload).is_err(), "the aborted ingest must not produce a receipt");
        heads
    });
    for honest in [0, 2] {
        let err = served[honest].as_ref().expect_err("honest custodian must abort");
        assert!(kos_check_failure(err).is_some(), "custodian {honest} aborted with: {err}");
    }
    for (i, state) in states.iter().enumerate() {
        assert!(state.realm_is_poisoned(realm), "custodian {i}");
        assert!(state.realm_snapshot(realm).is_none(), "custodian {i} kept realm state after the abort");
    }

    // A fresh transport with three honest custodians cannot bring the realm back.
    let ((), served) = stateful_session(&mut states, &seeds, context, [Fault::Honest; 3], |owner| {
        owner.track_realm(realm, heads).unwrap();
        let cands = vec![ep.t[&1].clone()];
        assert_poisoned(owner.query(realm, &ep.x[&1], &cands), realm);
        assert_poisoned(owner.revoke_episode(realm, 1, &SCOPE), realm);
        assert_poisoned(owner.ingest(realm, 2, &IngestPayload::honest(&ep.x[&2], &ep.t[&2])), realm);
        assert_poisoned(owner.setup(realm), realm);
    });
    assert!(served.iter().all(|r| r.is_ok()), "{served:?}");
    assert!(states.iter().all(|s| s.realm_is_poisoned(realm) && s.realm_snapshot(realm).is_none()));
}

#[test]
fn single_column_probe_is_invisible_or_fatal_never_a_retryable_mac_failure() {
    // Probing one column passes at an honest sender exactly when that sender's `delta` bit is 0
    // (see `ole::tests::rejects_single_column_probe_exactly_when_it_guesses_delta_wrong`). Seen
    // from outside: either both honest senders had a 0 there and the run is indistinguishable
    // from an honest one, or a sender aborts with the KOS15 error before it sends anything
    // derived from its rows. There is no third outcome in which a MAC check fails and the realm
    // lives on.
    let ep = episodes();
    let cands = vec![ep.t[&1].clone()];
    let (mut invisible, mut fatal) = (0, 0);
    for (realm, column) in [(91u64, 0u32), (92, 37), (93, 64), (94, 127), (95, 5), (96, 90)] {
        let mut m = mesh_with_faults([Fault::Honest, Fault::InconsistentChoiceColumns(1u128 << column), Fault::Honest]);
        m.owner.setup(realm).unwrap();
        match m.owner.ingest(realm, 1, &IngestPayload::honest(&ep.x[&1], &ep.t[&1])) {
            Ok(outcome) => {
                outcome.verdict.expect("an undetected probe changes nothing");
                assert!(m.owner.query(realm, &ep.x[&1], &cands).unwrap().is_some());
                m.close();
                invisible += 1;
            }
            Err(_) => {
                drop(m.owner);
                let served: Vec<_> = m.threads.into_iter().map(|t| t.join().unwrap()).collect();
                cleanup_dir(&m.dir);
                let kos_aborts = [0, 2]
                    .iter()
                    .filter(|&&i| served[i].as_ref().err().is_some_and(|e| kos_check_failure(e).is_some()))
                    .count();
                assert!(kos_aborts >= 1, "abort without a KOS15 failure at an honest sender");
                fatal += 1;
            }
        }
    }
    assert_eq!(invisible + fatal, 6);
}

/// A legacy 688 B (pre-`N`) three-custodian algebraic core captured from a live erasure
/// (SHA-256 `1753557a...3e17c946`): `realm || target || 3 x (commit || pi || tag)`.
const FIXTURE_ERASURE_CORE: &[u8] = include_bytes!("fixtures/erasure_receipt_688b.bin");

/// Lifts the legacy core into the `N`-custodian layout (inserting `N = 3` after `target`),
/// renumbers realm and target to job 42, recomputes the tags, and attests it with the Ed448
/// seeds `[0xA1; 57]`, `[0xA2; 57]`, `[0xA3; 57]` for program `[0x43; 32]`. Ed448 signing is
/// deterministic, so the receipt bytes are too.
fn cross_repo_receipt() -> (ErasureReceipt, ErasureScope, [CustodianPk; 3]) {
    assert_eq!(FIXTURE_ERASURE_CORE.len(), 688);
    let mut core = FIXTURE_ERASURE_CORE[..16].to_vec();
    core.push(3);
    core.extend_from_slice(&FIXTURE_ERASURE_CORE[16..]);
    assert_eq!(core.len(), erasure_receipt_core_bytes(3));
    let mut padded = core;
    padded.resize(erasure_receipt_bytes(3), 0);
    let mut rc = ErasureReceipt::from_bytes(&padded).expect("canonical fixture core");
    assert_eq!((rc.realm, rc.target), (10, 5));
    let scope = ErasureScope { program: [0x43; 32], job_id: 42 };
    rc.realm = 42;
    rc.target = 42;
    rc.prev_commits = vec![[0x11; 32], [0x22; 32], [0x33; 32]];
    rc.transcript_tags =
        (0..3).map(|i| erasure_transcript_tag(i, 42, 42, &rc.prev_commits, &rc.commits, &rc.pi)).collect();
    let keys = [0xA1u8, 0xA2, 0xA3].map(|b| Ed448SigningKey::from_seed([b; SECRET_KEY_LEN]));
    let committee: [CustodianPk; 3] = std::array::from_fn(|i| keys[i].verifying_key().0);
    rc.custodian_pks = committee.to_vec();
    let digest = rc.attestation_digest(&scope);
    rc.signatures = keys.iter().map(|k| erasure_sign(k, &digest)).collect();
    (rc, scope, committee)
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

#[test]
fn erasure_attestation_matches_the_v5_digest_preimage() {
    use dark_pcg_custody::turboshake::turboshake256;

    let (rc, scope, committee) = cross_repo_receipt();

    // The preimage restated from `hfhss-wire/src/erasure.rs` and hashed in one shot:
    //   core_digest = TurboSHAKE256(0x23; core)
    //   TurboSHAKE256(0x23; b"dreggference/erasure-attest/v5" || program[32] || job_id le64 ||
    //                 realm le64 || target le64 || N le64 || prev_commits[N][32] || commits[N][32] ||
    //                 core_digest[32])
    let core = rc.to_core_bytes();
    assert_eq!(core.len(), 17 + 3 * 224);
    let mut core_digest = [0u8; 32];
    turboshake256(&core, 0x23, &mut core_digest);
    let mut preimage = b"dreggference/erasure-attest/v5".to_vec();
    preimage.extend_from_slice(&[0x43; 32]);
    for v in [42u64, 42, 42, 3] {
        preimage.extend_from_slice(&v.to_le_bytes());
    }
    for commit in rc.prev_commits.iter().chain(&rc.commits) {
        preimage.extend_from_slice(commit);
    }
    preimage.extend_from_slice(&core_digest);
    assert_eq!(preimage.len(), 30 + 32 + 4 * 8 + 6 * 32 + 32);
    let mut expected = [0u8; 32];
    turboshake256(&preimage, 0x23, &mut expected);
    assert_eq!(rc.attestation_digest(&scope), expected);
    assert_eq!(ERASURE_ATTEST_DOMAIN, b"dreggference/erasure-attest/v5");

    // Wire layout: core || prev_commits || Ed448 pks || Ed448 sigs.
    let bytes = rc.to_bytes();
    assert_eq!(bytes.len(), 17 + 427 * 3);
    assert_eq!(&bytes[..17], [&42u64.to_le_bytes()[..], &42u64.to_le_bytes(), &[3]].concat());
    let (c, p) = (core.len(), core.len() + 3 * 32);
    assert_eq!(bytes[c..p], rc.prev_commits.concat());
    assert_eq!(bytes[p..p + 3 * PUBLIC_KEY_LEN], committee.concat());
    assert_eq!(bytes[p + 3 * PUBLIC_KEY_LEN..], rc.signatures.concat());
    // Each signature is a strict RFC 8032 Ed448 signature under ERASURE_SIGN_CONTEXT.
    for (pk, sig) in committee.iter().zip(&rc.signatures) {
        assert!(erasure_verify(pk, &expected, sig));
    }
    let mut bytes_digest = [0u8; 32];
    turboshake256(&bytes, 0x23, &mut bytes_digest);
    assert_eq!(hex(&expected), PINNED_ATTESTATION_DIGEST);
    assert_eq!(hex(&bytes_digest), PINNED_RECEIPT_COMMIT);
    assert_eq!(hex(&rc.signatures[0]), PINNED_SIGNATURE_0);

    assert_eq!(ErasureReceipt::from_bytes(&bytes).as_ref(), Some(&rc));
    assert_eq!(rc.verify_settlement(&scope, &committee, &rc.prev_commits), Ok(()));
    // The signatures are bound to the program and the job.
    for wrong in [
        ErasureScope { program: [0x44; 32], job_id: 42 },
        ErasureScope { program: [0x43; 32], job_id: 43 },
    ] {
        assert_eq!(rc.verify(&wrong, &committee, &rc.prev_commits), Err(ErasureReject::InvalidSignature));
    }
    // Settlement accepts only `realm == target == job_id`.
    let other_job = ErasureScope { program: [0x43; 32], job_id: 43 };
    assert_eq!(
        rc.verify_settlement(&other_job, &committee, &rc.prev_commits),
        Err(ErasureReject::TranscriptBinding)
    );
}

const PINNED_ATTESTATION_DIGEST: &str = "375153d4b25eab9dc725791a08bdc72a888cf9a911260815cd4f0cf4553ddf4f";
const PINNED_RECEIPT_COMMIT: &str = "f08eb36f29aae2926a32399bc8954778eb430b86146a993c6d614c8e227d6cda";
const PINNED_SIGNATURE_0: &str = "2d91a7a3813fcd0121d2aacd64b10e21949567e014eda16b4d02279f34ee6db872ac8bd5bbf8\
                                  189385156011e3e8b96e220d88d70d98558600e585e5afd841a56d2b3754483fa953fe30d630\
                                  faa728ac7048b69b82cbd6b93d45a2a6cdf132b7f3ec058453ead8f1cd236cf70dda55581e00";

#[test]
fn live_revocation_is_attested_for_its_scope_only() {
    let ep = episodes();
    let mut m = mesh();
    ingest_all(&mut m.owner, 42, &ep, &[1]);
    let payload = IngestPayload::honest(&ep.x[&2], &ep.t[&2]);
    m.owner.ingest(42, 42, &payload).unwrap().verdict.unwrap();
    let prior = m.owner.realm_state_commits(42).unwrap();
    let pks = m.owner.custodian_pks();
    let rc = m.owner.revoke_episode(42, 42, &SCOPE).unwrap().receipt;
    assert_eq!(rc.verify_settlement(&SCOPE, &pks, &prior), Ok(()));
    let wrong_program = ErasureScope { program: [0x44; 32], ..SCOPE };
    let wrong_job = ErasureScope { job_id: 41, ..SCOPE };
    assert_eq!(rc.verify(&wrong_program, &pks, &prior), Err(ErasureReject::InvalidSignature));
    assert_eq!(rc.verify(&wrong_job, &pks, &prior), Err(ErasureReject::InvalidSignature));
    // The acknowledged transition replays only for the scope it was signed for.
    let replay = m.owner.revoke_episode(42, 42, &SCOPE).err().expect("a replay cannot advance the chain");
    assert!(replay.to_string().contains("invalid revocation"), "{replay}");
    assert!(m.owner.revoke_episode(42, 42, &wrong_job).is_err());
    m.close();
}

fn custodian_seeds_n(rng: &mut OsEntropy, n: usize) -> Vec<[u8; SECRET_KEY_LEN]> {
    (0..n)
        .map(|_| {
            let mut seed = [0u8; SECRET_KEY_LEN];
            rng.fill(&mut seed);
            seed
        })
        .collect()
}

fn custodian_pks_of_n(seeds: &[[u8; SECRET_KEY_LEN]]) -> Vec<CustodianPk> {
    seeds.iter().map(|s| Ed448SigningKey::from_seed(*s).verifying_key().0).collect()
}

fn custodian_seeds(rng: &mut OsEntropy) -> [[u8; SECRET_KEY_LEN]; 3] {
    custodian_seeds_n(rng, 3).try_into().unwrap()
}

fn custodian_pks_of(seeds: &[[u8; SECRET_KEY_LEN]; 3]) -> [CustodianPk; 3] {
    custodian_pks_of_n(seeds).try_into().unwrap()
}

#[test]
fn n_custodian_committees_5_and_7_revoke_verify_and_reject_tamper() {
    let ep = episodes();
    let ids = [1u64, 3, 5];
    let kept = [1u64, 3];
    let cands: Vec<Vec<i64>> = (1..=8u64).map(|e| ep.t[&e].clone()).collect();
    let own5 = {
        let s = reference_step(&ep.x[&5], &ep.t[&5]);
        let tu: i64 = ep.t[&5].iter().zip(&s.u).map(|(a, b)| a * b).sum();
        let vx: i64 = s.v.iter().zip(&ep.x[&5]).map(|(a, b)| a * b).sum();
        tu * vx
    };

    for (n, realm_a, realm_b) in [(5usize, 501u64, 502u64), (7usize, 701u64, 702u64)] {
        let mut m = mesh_with_faults_n(&vec![Fault::Honest; n]);
        let o = &mut m.owner;
        assert_eq!(o.n_custodians(), n);
        ingest_all(o, realm_a, &ep, &ids);
        ingest_all(o, realm_b, &ep, &kept);

        let q5_before = o.query(realm_a, &ep.x[&5], &cands).unwrap().expect("pre-revoke query");
        assert_eq!(argmax(&q5_before), 4, "N={n}: episode 5 must be top-1 before erasure");

        let prev_commits = o.realm_state_commits(realm_a).unwrap();
        let custodians = o.custodian_pks();
        assert_eq!(prev_commits.len(), n);
        assert_eq!(custodians.len(), n);

        let rv = o.revoke_episode(realm_a, 5, &SCOPE).unwrap();
        assert_eq!(rv.custodian_ok, vec![true; n]);
        assert_eq!(rv.receipt.custodians(), n);
        assert_eq!(rv.receipt.to_core_bytes().len(), erasure_receipt_core_bytes(n));
        let bytes = rv.receipt.to_bytes();
        assert_eq!(bytes.len(), erasure_receipt_bytes(n));
        assert_eq!(bytes.len(), 17 + 427 * n);
        assert_eq!(rv.receipt.verify(&SCOPE, &custodians, &prev_commits), Ok(()));
        assert_eq!(ErasureReceipt::from_bytes(&bytes).as_ref(), Some(&rv.receipt));
        assert_eq!(ErasureReceipt::from_dcbor(&rv.receipt.to_dcbor()).as_ref(), Some(&rv.receipt));

        // Wrong scope, wrong prev_commits, and wrong committee size/order must all be rejected.
        let wrong_scope = ErasureScope { job_id: SCOPE.job_id + 1, ..SCOPE };
        assert_eq!(rv.receipt.verify(&wrong_scope, &custodians, &prev_commits), Err(ErasureReject::InvalidSignature));
        assert_eq!(rv.receipt.verify(&SCOPE, &custodians, &rv.receipt.commits), Err(ErasureReject::PrevCommitMismatch));
        assert_eq!(rv.receipt.verify(&SCOPE, &custodians[..n - 1], &prev_commits), Err(ErasureReject::CustodianMismatch));

        // Byte-level tamper rejection across every header byte and the start/mid/end bytes of every
        // field (per-custodian core: commit, pi[0..4], tag; attestation: prev_commit, pk, sig)
        // for every custodian in N=5 and N=7.
        let mut tamper_offsets: Vec<usize> = (0..17).collect();
        let mut off = 17usize;
        for _ in 0..n {
            for field_len in [32usize, 40, 40, 40, 40, 32] {
                tamper_offsets.push(off);
                tamper_offsets.push(off + field_len / 2);
                tamper_offsets.push(off + field_len - 1);
                off += field_len;
            }
        }
        for field_len in [32usize, 57, SIGNATURE_LEN] {
            for _ in 0..n {
                tamper_offsets.push(off);
                tamper_offsets.push(off + field_len / 2);
                tamper_offsets.push(off + field_len - 1);
                off += field_len;
            }
        }
        assert_eq!(off, bytes.len());
        for pos in tamper_offsets {
            let mut flip = bytes.clone();
            flip[pos] ^= 1;
            let rejected = match ErasureReceipt::from_bytes(&flip) {
                None => true,
                Some(r) => r.verify(&SCOPE, &custodians, &prev_commits).is_err(),
            };
            assert!(rejected, "N={n}: flipped byte offset {pos} was accepted!");
        }
        // Also explicitly check the penultimate signature byte of every custodian.
        for i in 0..n {
            let mut bad = rv.receipt.clone();
            bad.signatures[i][SIGNATURE_LEN - 2] ^= 1;
            assert_eq!(bad.verify(&SCOPE, &custodians, &prev_commits), Err(ErasureReject::InvalidSignature));
        }

        // Post-revocation query matches counterfactual twin exactly.
        let q5_after = o.query(realm_a, &ep.x[&5], &cands).unwrap().expect("post-revoke query");
        let q5_twin = o.query(realm_b, &ep.x[&5], &cands).unwrap().expect("twin query");
        assert_eq!(q5_after, q5_twin);
        assert_eq!(q5_before[4].memory - q5_after[4].memory, own5, "N={n}: removed exact episode 5 term");
        assert_ne!(argmax(&q5_after), 4);

        let snaps = m.close_with_snapshots();
        assert_eq!(snaps.len(), n);
        let u_parts: Vec<&[u64]> = snaps.iter().map(|s| s[&realm_a].agg_u.as_slice()).collect();
        let v_parts: Vec<&[u64]> = snaps.iter().map(|s| s[&realm_a].agg_v.as_slice()).collect();
        let (want_u, want_v) = cleartext_factors(&ep, &kept);
        assert_eq!(recon_vec_n(&u_parts), want_u);
        assert_eq!(recon_vec_n(&v_parts), want_v);
        for snap in &snaps {
            assert!(!snap[&realm_a].table.contains_key(&5));
        }
    }
}

#[test]
fn n_custodian_5_and_7_reject_lazy_and_stale_custodians_up_to_n_minus_1_corrupt() {
    let ep = episodes();
    let cands: Vec<Vec<i64>> = [1u64, 2, 3].iter().map(|e| ep.t[e].clone()).collect();

    let cases = [
        // N = 5: single lazy custodian.
        (510u64, 0usize, vec![Fault::Honest, Fault::Honest, Fault::LazyRevocation, Fault::Honest, Fault::Honest]),
        // N = 5: 4-of-5 colluding lazy custodians against 1 honest custodian!
        (511u64, 3usize, vec![Fault::LazyRevocation, Fault::LazyRevocation, Fault::LazyRevocation, Fault::Honest, Fault::LazyRevocation]),
        // N = 7: 6-of-7 colluding stale-replay custodians against 1 honest custodian!
        (710u64, 4usize, vec![
            Fault::StaleReplay,
            Fault::StaleReplay,
            Fault::StaleReplay,
            Fault::StaleReplay,
            Fault::Honest,
            Fault::StaleReplay,
            Fault::StaleReplay,
        ]),
    ];

    for (realm, honest_id, faults) in cases {
        let n = faults.len();
        let mut m = mesh_with_faults_n(&faults);
        let o = &mut m.owner;
        ingest_all(o, realm, &ep, &[1, 2, 3]);
        assert!(o.query(realm, &ep.x[&2], &cands).unwrap().is_some());
        let prev_commits = o.realm_state_commits(realm).unwrap();
        let custodians = o.custodian_pks();

        let rv = o.revoke_episode(realm, 2, &SCOPE).unwrap();
        assert_eq!(rv.receipt.verify(&SCOPE, &custodians, &prev_commits), Err(ErasureReject::ValueRelation));
        let mac_sum = rv.receipt.pi.iter().fold(Ext5::ZERO, |acc, row| acc + row[3]);
        assert_ne!(mac_sum, Ext5::ZERO, "N={n}: honest alpha must fail live-state MAC check");
        assert_eq!(rv.receipt.signatures[honest_id], [0u8; SIGNATURE_LEN]);
        assert_eq!(rv.custodian_ok, vec![false; n]);
        assert_eq!(o.realm_state_commits(realm), Some(prev_commits));
        assert_poisoned(o.query(realm, &ep.x[&2], &cands), realm);
        for snap in m.close_with_snapshots() {
            assert!(!snap.contains_key(&realm), "N={n}: rejected revocation must destroy realm");
        }
    }
}

#[test]
fn n_custodian_5_four_corrupt_pre_and_post_snapshots_cannot_recover_erased_episode() {
    let _permit = MeshPermit::acquire();
    let n = 5usize;
    let realm = 520u64;
    let ep = episodes();
    let ids = [2u64, 5, 7];
    let mut rng = OsEntropy::open().unwrap();
    let seeds = custodian_seeds_n(&mut rng, n);
    let pks = custodian_pks_of_n(&seeds);
    let context = [0x5Au8; 32];
    let checkpoint = [0xC3u8; 32];
    let mut states: Vec<PlasticCustodianState> = (0..n)
        .map(|i| PlasticCustodianState::new(pks[i], i, realm, context, checkpoint))
        .collect();

    let run_session = |states: &mut [PlasticCustodianState],
                       seeds: &[[u8; SECRET_KEY_LEN]],
                       pks: &[CustodianPk],
                       tag_prefix: &str,
                       drive: &dyn Fn(&mut PlasticOwner) -> Vec<[u8; 32]>| {
        let mut tag = [0u8; 8];
        OsEntropy::open().unwrap().fill(&mut tag);
        let hex: String = tag.iter().map(|b| format!("{b:02x}")).collect();
        let dir = std::env::temp_dir().join(format!("{tag_prefix}-{}-{hex}", std::process::id()));
        std::fs::create_dir(&dir).unwrap();
        let out = std::thread::scope(|sc| {
            let mut handles = Vec::new();
            for (i, st) in states.iter_mut().enumerate() {
                let d = dir.clone();
                let sk = Ed448SigningKey::from_seed(seeds[i]);
                handles.push(sc.spawn(move || {
                    PlasticCustodian::start_n_with_key_and_fault(i, n, &d, sk, Fault::Honest)?
                        .serve_with_state(st, context)
                }));
            }
            let mut owner = PlasticOwner::connect_pinned(&dir, pks).unwrap();
            let res = drive(&mut owner);
            owner.shutdown().unwrap();
            for h in handles {
                h.join().unwrap().unwrap();
            }
            res
        });
        cleanup_dir_n(&dir, n);
        out
    };

    let pre_commits = run_session(&mut states, &seeds, &pks, "pmt-n5-s1", &|owner| {
        ingest_all(owner, realm, &ep, &ids);
        owner.realm_state_commits(realm).unwrap()
    });
    let pre_snaps: Vec<PlasticRealmSnapshot> =
        states.iter().map(|st| st.realm_snapshot(realm).expect("pre snapshot")).collect();

    run_session(&mut states, &seeds, &pks, "pmt-n5-s2", &|owner| {
        owner.track_realm(realm, &pre_commits).unwrap();
        let rv = owner.revoke_episode(realm, 5, &SCOPE).unwrap();
        assert_eq!(rv.custodian_ok, vec![true; n]);
        assert_eq!(rv.receipt.verify(&SCOPE, &pks, &pre_commits), Ok(()));
        rv.receipt.commits
    });
    let post_snaps: Vec<PlasticRealmSnapshot> =
        states.iter().map(|st| st.realm_snapshot(realm).expect("post snapshot")).collect();

    let s5 = reference_step(&ep.x[&5], &ep.t[&5]);
    let target_u_fp: Vec<u64> = s5.u.iter().map(|&v| field::from_i64(v)).collect();
    let rho_u: Vec<Vec<u64>> = (0..n)
        .map(|i| {
            (0..DK)
                .map(|k| field::sub(post_snaps[i].agg_u[k], field::sub(pre_snaps[i].agg_u[k], pre_snaps[i].table[&5].0[k])))
                .collect()
        })
        .collect();
    for k in 0..DK {
        assert_eq!(rho_u.iter().fold(0u64, |acc, r| field::add(acc, r[k])), 0);
    }

    // For every lone honest custodian h in 0..5, the 4 corrupt pre+post snapshots remain compatible
    // with an arbitrary counterfactual target episode (all-zero u').
    for honest in 0..n {
        let sum_corrupt: Vec<u64> = (0..DK)
            .map(|k| {
                (0..n)
                    .filter(|&i| i != honest)
                    .fold(0u64, |acc, i| field::add(acc, pre_snaps[i].table[&5].0[k]))
            })
            .collect();
        assert_ne!(sum_corrupt, target_u_fp, "4 corrupt shares must not reconstruct u");
        for k in 0..DK {
            let cf_u_h = field::sub(pre_snaps[honest].table[&5].0[k], target_u_fp[k]);
            let cf_agg_u_h = field::sub(pre_snaps[honest].agg_u[k], target_u_fp[k]);
            assert_eq!(field::add(cf_u_h, sum_corrupt[k]), 0);
            assert_eq!(field::add(field::sub(cf_agg_u_h, cf_u_h), rho_u[honest][k]), post_snaps[honest].agg_u[k]);
        }
    }
}
