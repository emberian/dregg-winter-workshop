// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Plastic-memory mesh: three custodian threads over real `UnixStream` sockets, one owner.

use std::collections::BTreeMap;
use std::path::PathBuf;
use std::thread::JoinHandle;

use dark_pcg_custody::dcbor::{decode, encode_to_vec, Cbor};
use dark_pcg_custody::entropy::OsEntropy;
use dark_pcg_custody::field::{self, Ext5, P61};
use dark_pcg_custody::turboshake::TurboShake256;
use dark_pcg_custody::verifiable_unlearn::*;

struct MeshHandle {
    owner: PlasticOwner,
    threads: Vec<JoinHandle<std::io::Result<()>>>,
    dir: PathBuf,
}

fn mesh() -> MeshHandle {
    let mut rng = OsEntropy::open().unwrap();
    let mut tag = [0u8; 8];
    rng.fill(&mut tag);
    let hex: String = tag.iter().map(|b| format!("{b:02x}")).collect();
    let dir = std::env::temp_dir().join(format!("pmt-{}-{hex}", std::process::id()));
    std::fs::create_dir(&dir).unwrap();
    let threads = (0..3)
        .map(|i| {
            let d = dir.clone();
            std::thread::spawn(move || PlasticCustodian::start(i, &d)?.serve())
        })
        .collect();
    let owner = PlasticOwner::connect(&dir).unwrap();
    MeshHandle { owner, threads, dir }
}

impl MeshHandle {
    fn close(mut self) {
        self.owner.shutdown().unwrap();
        for t in self.threads {
            t.join().unwrap().unwrap();
        }
        for i in 0..3 {
            for f in [format!("pm-peer{i}.sock"), format!("pm-owner{i}.sock")] {
                let _ = std::fs::remove_file(self.dir.join(f));
            }
        }
        let _ = std::fs::remove_dir(&self.dir);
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

fn cleartext_memory(ep: &Episodes, ids: &[u64]) -> Vec<i64> {
    let mut m = vec![0i64; MAT];
    for e in ids {
        let s = reference_step(&ep.x[e], &ep.t[e]);
        for (a, b) in m.iter_mut().zip(outer(&s.u, &s.v)) {
            *a += b;
        }
    }
    m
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

#[test]
fn reference_step_is_the_exact_vjp() {
    // 2 (L(E_ij) - L(0)) = 2 g_ij + x_j^2 exactly for L(W) = 1/2 |(I + W) x - t|^2.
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
    let before = o.audit(10).unwrap();
    assert_eq!(before.agg, cleartext_memory(&ep, &all));

    let rv = o.revoke_episode(10, 5).unwrap();
    assert_eq!(rv.custodian_ok, [true; 3]);
    assert_eq!(rv.receipt.verify(), Ok(()));
    let bytes = rv.receipt.to_bytes();
    assert_eq!(bytes.len(), 592);
    assert_eq!(ErasureReceipt::from_bytes(&bytes).as_ref(), Some(&rv.receipt));
    assert_eq!(ErasureReceipt::from_dcbor(&rv.receipt.to_dcbor()).as_ref(), Some(&rv.receipt));

    // (a) twin world: reconstructed adapter and table equal the run that never saw episode 5.
    let after = o.audit(10).unwrap();
    let twin = o.audit(11).unwrap();
    assert_eq!(after.agg, twin.agg);
    assert_eq!(after.agg, cleartext_memory(&ep, &seven));
    assert_eq!(after.table, twin.table);
    assert!(!after.table.contains_key(&5));
    for i in 0..3 {
        assert_ne!(after.agg_shares[i], twin.agg_shares[i]);
        independent(&before.agg_shares[i], &after.agg_shares[i]);
        for e in &seven {
            independent(&before.table_shares[i][e], &after.table_shares[i][e]);
        }
    }

    // (b) behaviour: exactly the twin's scores; episode 3 intact.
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
    m.close();
}

/// Refreshed shares look independent of the old ones: no equal coordinates, uniform top nibble
/// of the difference, no linear correlation.
fn independent(old: &[u64], new: &[u64]) {
    assert_eq!(old.len(), new.len());
    let n = old.len() as f64;
    let mut hist = [0f64; 16];
    let mut equal = 0;
    for (a, b) in old.iter().zip(new) {
        if a == b {
            equal += 1;
        }
        let d = field::sub(*b, *a);
        hist[((d as u128 * 16) / P61 as u128) as usize] += 1.0;
    }
    assert!(equal <= 1, "{equal} equal coordinates");
    let chi2: f64 = hist.iter().map(|h| (h - n / 16.0).powi(2) / (n / 16.0)).sum();
    assert!(chi2 < 60.0, "chi2 = {chi2}");
    let f = |v: &[u64]| v.iter().map(|x| *x as f64 / P61 as f64).collect::<Vec<_>>();
    let (a, b) = (f(old), f(new));
    let (ma, mb) = (a.iter().sum::<f64>() / n, b.iter().sum::<f64>() / n);
    let cov: f64 = a.iter().zip(&b).map(|(x, y)| (x - ma) * (y - mb)).sum::<f64>();
    let va: f64 = a.iter().map(|x| (x - ma).powi(2)).sum();
    let vb: f64 = b.iter().map(|y| (y - mb).powi(2)).sum();
    let r = cov / (va * vb).sqrt();
    assert!(r.abs() < 6.0 / n.sqrt(), "correlation {r}");
}

#[test]
fn erasure_receipt_teeth() {
    let ep = episodes();
    let mut m = mesh();
    ingest_all(&mut m.owner, 20, &ep, &[1, 2, 5]);
    let rc = m.owner.revoke_episode(20, 5).unwrap().receipt;
    assert_eq!(rc.verify(), Ok(()));
    for (i, k, want) in [
        (0, 0, ErasureReject::ValueRelation),
        (1, 1, ErasureReject::MacRelation),
        (2, 3, ErasureReject::StateMacCheck),
    ] {
        let mut bad = rc.clone();
        bad.pi[i][k] = bad.pi[i][k].add(Ext5::ONE);
        assert_eq!(bad.verify(), Err(want));
    }
    let bytes = rc.to_bytes();
    assert!(ErasureReceipt::from_bytes(&bytes[..591]).is_none());
    let mut nc = bytes.clone();
    nc[16 + 32..16 + 40].copy_from_slice(&P61.to_le_bytes());
    assert!(ErasureReceipt::from_bytes(&nc).is_none(), "non-canonical field element");
    let mut flip = bytes.clone();
    flip[16 + 32 + 3] ^= 1;
    assert!(ErasureReceipt::from_bytes(&flip).unwrap().verify().is_err());
    m.close();
}

fn faulty_revocation(f: Fault) {
    let ep = episodes();
    let cands: Vec<Vec<i64>> = (1..=4).map(|e| ep.t[&e].clone()).collect();
    let mut m = mesh();
    let o = &mut m.owner;
    ingest_all(o, 30, &ep, &[1, 2, 3, 4]);
    assert!(o.query(30, &ep.x[&3], &cands).unwrap().is_some());
    o.inject_fault(30, 1, f).unwrap();
    let rv = o.revoke_episode(30, 3).unwrap();
    // The liar reports honest-looking fingerprints; the state MAC check is what catches it.
    assert_eq!(rv.receipt.sum_check_value_mac(), (true, true));
    assert_eq!(rv.receipt.verify(), Err(ErasureReject::StateMacCheck), "{f:?}");
    assert_eq!(rv.custodian_ok, [false; 3]);
    assert!(o.query(30, &ep.x[&3], &cands).unwrap().is_none(), "later queries abort");
    m.close();
}

trait SumCheck {
    fn sum_check_value_mac(&self) -> (bool, bool);
}

impl SumCheck for ErasureReceipt {
    fn sum_check_value_mac(&self) -> (bool, bool) {
        let s = |k: usize| self.pi[0][k].add(self.pi[1][k]).add(self.pi[2][k]) == Ext5::ZERO;
        (s(0), s(1))
    }
}

#[test]
fn lazy_revocation_is_caught() {
    faulty_revocation(Fault::LazyRevocation);
}

#[test]
fn stale_share_replay_is_caught() {
    faulty_revocation(Fault::StaleReplay);
}

#[test]
fn poisoned_updates_are_rejected_and_leave_state_untouched() {
    let ep = episodes();
    let mut m = mesh();
    let o = &mut m.owner;
    ingest_all(o, 40, &ep, &[1, 2]);
    let before = o.audit(40).unwrap();
    let (x, t) = (ep.x[&3].clone(), ep.t[&3].clone());

    // (i) wraparound: plane 7 of x_0 carries 2^54 instead of a bit (x_0 = 2^61-ish mod p).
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
    let uf: Vec<u64> = (0..DK).map(|k| field::sub(field::from_i64(t[k]), xf[k])).collect();
    p.dense = (0..MAT).map(|i| field::mul(uf[i / DK], xf[i % DK])).collect();
    assert_eq!(o.ingest(40, 3, &p).unwrap().verdict, Err(IngestReject::NotBits));

    // (ii) magnitude explosion within 8 bits: saturated key, |x|^2 = 256 * 127^2 >= 2 STEP_DEN.
    let xs = vec![127i64; DK];
    assert_eq!(o.ingest(40, 4, &IngestPayload::honest(&xs, &t)).unwrap().verdict, Err(IngestReject::LossNotReduced));

    // (iii) dense update scaled 1000x away from the gradient it claims.
    let mut p = IngestPayload::honest(&x, &t);
    p.dense.iter_mut().for_each(|v| *v = field::mul(*v, 1000));
    let out = o.ingest(40, 5, &p).unwrap();
    assert_eq!(out.verdict, Err(IngestReject::NotGradientStep));

    // (iv) a single off-by-one entry is still caught by Freivalds.
    let mut p = IngestPayload::honest(&x, &t);
    p.dense[777] = field::add(p.dense[777], 1);
    assert_eq!(o.ingest(40, 6, &p).unwrap().verdict, Err(IngestReject::NotGradientStep));

    let after = o.audit(40).unwrap();
    assert_eq!(after.agg_shares, before.agg_shares, "rejected updates never touch the state");
    assert_eq!(after.table.keys().copied().collect::<Vec<_>>(), vec![1, 2]);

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
    assert_eq!(bad.verify(), Err(IngestReject::NotBits), "a forged reject verdict is still a reject");
    let mut enc = ok.receipt.to_dcbor();
    let last = enc.len() - 1;
    enc[last] ^= 0x40;
    assert!(EpisodeUpdateReceipt::from_dcbor(&enc).is_none_or(|r| r != ok.receipt));
    m.close();
}
