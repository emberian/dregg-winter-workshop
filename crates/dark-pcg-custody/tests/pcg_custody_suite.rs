// SPDX-License-Identifier: Apache-2.0 OR MIT
use dark_pcg_custody::entropy::OsEntropy;
use dark_pcg_custody::field::{self, Ext5, P61};
use dark_pcg_custody::ggm::{self, GgmKey};
use dark_pcg_custody::ntt::Ntt;
use dark_pcg_custody::revocable_custody::{Custodian, CustodianFault, Owner, RevocationProof, REVOCATION_PROOF_BYTES};
use dark_pcg_custody::silent_pcg::*;
use dark_pcg_custody::turboshake::{turboshake256, TurboShake256};

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

#[test]
fn turboshake256_reference_vectors() {
    let mut o = [0u8; 64];
    turboshake256(b"", 0x1F, &mut o);
    assert_eq!(hex(&o), "367a329dafea871c7802ec67f905ae13c57695dc2c6663c61035f59a18f8e7db11edc0e12e91ea60eb6b32df06dd7f002fbafabb6e13ec1cc20d995547600db0");
    let m17: Vec<u8> = (0..17).map(|i| (i % 251) as u8).collect();
    let mut o = [0u8; 32];
    turboshake256(&m17, 0x1F, &mut o);
    assert_eq!(hex(&o), "b3bab0300e6a191fbe6137939835923578794ea54843f5011090fa2f3780a9e5");
    let m300: Vec<u8> = (0..300).map(|i| (i % 251) as u8).collect();
    let mut o = [0u8; 40];
    turboshake256(&m300, 0x0B, &mut o);
    assert_eq!(hex(&o), "ae2c40b9e434886122ffcd032e883ab905b7b596956c5b0e6b6d84143df48197fc431a4de28f980c");
    let mut o = [0u8; 200];
    turboshake256(&[0xff; 135], 0x07, &mut o);
    assert!(hex(&o).starts_with("29fec2efa1033b15351215d6048c112c27d7c36de31343b5ba7e3341f16d160a"));
    assert!(hex(&o).ends_with("83fa2140dd09693f01"));
    let mut o = [0u8; 16];
    turboshake256(&[0u8; 136], 0x01, &mut o);
    assert_eq!(hex(&o), "95f223e4a339a5be3740d8b97ace71a7");
    let mut h = TurboShake256::new(0x0B);
    h.absorb(&m300[..7]).absorb(&m300[7..200]).absorb(&m300[200..]);
    let mut o2 = [0u8; 40];
    h.squeeze(&mut o2[..13]);
    h.squeeze(&mut o2[13..]);
    let mut o1 = [0u8; 40];
    turboshake256(&m300, 0x0B, &mut o1);
    assert_eq!(o1, o2);
}

#[test]
fn p61_reduction_matches_u128_mod() {
    let mut e = OsEntropy::open().unwrap();
    let mut b = [0u8; 16];
    for _ in 0..200_000 {
        e.fill(&mut b);
        let x = u128::from_le_bytes(b);
        assert_eq!(field::reduce(x), (x % P61 as u128) as u64);
        let (a, c) = ((x as u64) % P61, ((x >> 64) as u64) % P61);
        assert_eq!(field::mul(a, c), ((a as u128 * c as u128) % P61 as u128) as u64);
    }
    for x in [0u128, 1, P61 as u128, (P61 as u128) * (P61 as u128) - 1, u128::MAX] {
        assert_eq!(field::reduce(x), (x % P61 as u128) as u64);
    }
}

#[test]
fn ext5_is_a_field_on_samples() {
    let mut h = TurboShake256::new(0x30);
    h.absorb(b"ext5");
    for _ in 0..50 {
        let a = Ext5::sample(&mut h);
        let b = Ext5::sample(&mut h);
        let c = Ext5::sample(&mut h);
        assert_eq!(a.mul(b), b.mul(a));
        assert_eq!(a.mul(b).mul(c), a.mul(b.mul(c)));
        assert_eq!(a.mul(b.add(c)), a.mul(b).add(a.mul(c)));
    }
    let x = Ext5([0, 1, 0, 0, 0]);
    assert_eq!(x.mul(x).mul(x).mul(x).mul(x), Ext5([5, 1, 0, 0, 0]));
}

#[test]
fn ntt_negacyclic_product() {
    let n = 64;
    let ntt = Ntt::new(n);
    let mut h = TurboShake256::new(0x31);
    let a: Vec<u64> = (0..n).map(|_| field::sample(&mut h)).collect();
    let b: Vec<u64> = (0..n).map(|_| field::sample(&mut h)).collect();
    let mut naive = vec![0u64; n];
    for i in 0..n {
        for j in 0..n {
            let p = field::mul(a[i], b[j]);
            if i + j < n {
                naive[i + j] = field::add(naive[i + j], p);
            } else {
                naive[i + j - n] = field::sub(naive[i + j - n], p);
            }
        }
    }
    let (mut ah, mut bh) = (a.clone(), b.clone());
    ntt.forward(&mut ah);
    ntt.forward(&mut bh);
    let mut c: Vec<u64> = ah.iter().zip(&bh).map(|(x, y)| field::mul(*x, *y)).collect();
    ntt.inverse(&mut c);
    assert_eq!(c, naive);
    let mut back = ah.clone();
    ntt.inverse(&mut back);
    assert_eq!(back, a);
}

#[test]
fn ggm_puncture_hides_exactly_the_point() {
    let mut e = OsEntropy::open().unwrap();
    let root = e.seed32();
    let full = GgmKey::new(root, 10);
    let leaves = ggm::expand_all(&root, 10);
    for x in [0u64, 1, 511, 512, 1023] {
        assert_eq!(full.eval(x).unwrap(), leaves[x as usize]);
    }
    let mut k = full.clone();
    assert!(k.puncture(77));
    assert!(k.puncture(900));
    assert!(!k.puncture(77));
    for x in 0..1024u64 {
        if x == 77 || x == 900 {
            assert!(k.eval(x).is_none());
        } else {
            assert_eq!(k.eval(x).unwrap(), leaves[x as usize]);
        }
    }
    assert!(k.size_bytes() < 2 * 10 * 44);
}

fn three_custodians() -> ([CustodianPcg; 3], PublicParams) {
    let mut e = OsEntropy::open().unwrap();
    let pair = [e.seed32(), e.seed32(), e.seed32()];
    let pp = PublicParams::new(e.seed32());
    (std::array::from_fn(|i| CustodianPcg::new(i, &pair[i], &pair[(i + 2) % 3])), pp)
}

fn sum3(v: [&[u64]; 3], k: usize) -> u64 {
    field::add(field::add(v[0][k], v[1][k]), v[2][k])
}

#[test]
fn silent_triples_are_correct_and_authenticated() {
    let (c, pp) = three_custodians();
    let t: [TripleShare; 3] = std::array::from_fn(|i| c[i].triples(&pp, 5).unwrap());
    let alpha = c[0].alpha_share().add(c[1].alpha_share()).add(c[2].alpha_share());
    for k in 0..RING_N {
        let x = sum3([&t[0].x.val, &t[1].x.val, &t[2].x.val], k);
        let y = sum3([&t[0].y.val, &t[1].y.val, &t[2].y.val], k);
        let z = sum3([&t[0].z, &t[1].z, &t[2].z], k);
        assert_eq!(z, field::mul(x, y));
        let m = t[0].x.mac[k].add(t[1].x.mac[k]).add(t[2].x.mac[k]);
        assert_eq!(m, alpha.scale(x));
    }
    for i in 0..3 {
        assert_eq!(t[i].x.rep.own, t[(i + 1) % 3].x.rep.prev);
    }
    let t2: [TripleShare; 3] = std::array::from_fn(|i| c[i].triples(&pp, 6).unwrap());
    assert_eq!(sacrifice_check(&c, &t, &t2), Ok(()));
}

#[test]
fn direct_stream_scales_with_exact_len_and_pair_known_auth() {
    let (c, pp) = three_custodians();
    let alpha = c[0].alpha_share().add(c[1].alpha_share()).add(c[2].alpha_share());
    // Works for tiny len = 1 and len > RING_N without truncation waste.
    let small: [AuthShare; 3] = std::array::from_fn(|i| c[i].auth_vector(&pp, 1, 0, 1).unwrap());
    let x = sum3([&small[0].val, &small[1].val, &small[2].val], 0);
    let m = small[0].mac[0].add(small[1].mac[0]).add(small[2].mac[0]);
    assert_eq!(m, alpha.scale(x));
    let big: [AuthShare; 3] = std::array::from_fn(|i| c[i].auth_vector(&pp, 2, 0, RING_N + 17).unwrap());
    assert_eq!(big[0].val.len(), RING_N + 17);
    // pair_known_auth authenticates a pair-known scalar with zero messages.
    for pair in 0..3 {
        let v = 123_456_789u64;
        let parts: [(u64, Ext5); 3] = std::array::from_fn(|i| c[i].pair_known_auth(pair, v));
        assert_eq!(field::add(field::add(parts[0].0, parts[1].0), parts[2].0), v);
        assert_eq!(parts[0].1.add(parts[1].1).add(parts[2].1), alpha.scale(v));
    }
}

#[test]
fn sacrifice_and_mac_catch_tampering() {
    let (c, pp) = three_custodians();
    let mk = |b| -> [TripleShare; 3] { std::array::from_fn(|i| c[i].triples_len(&pp, b, 256).unwrap()) };
    let mut t = mk(9);
    t[1].z[123] = field::add(t[1].z[123], 1);
    assert_eq!(sacrifice_check(&c, &t, &mk(10)), Err(PcgError::TripleCheck));
    let mut t = mk(9);
    t[2].x.val[77] = field::add(t[2].x.val[77], 3);
    assert_eq!(sacrifice_check(&c, &t, &mk(10)), Err(PcgError::MacCheck));
}

#[test]
fn punctured_batch_is_unrecoverable_and_others_survive() {
    let (mut c, pp) = three_custodians();
    let before: Vec<u64> = c[0].auth_vector(&pp, 42, 7, 100).unwrap().val;
    let other: Vec<u64> = c[0].auth_vector(&pp, 43, 7, 100).unwrap().val;
    for p in c.iter_mut() {
        p.puncture(42);
    }
    assert!(matches!(c[0].auth_vector(&pp, 42, 7, 100), Err(PcgError::Punctured(42))));
    assert_ne!(before, other);
    assert_eq!(c[0].auth_vector(&pp, 43, 7, 100).unwrap().val, other);
    assert!(c[0].seed_bytes() < 8 * 1024);
}

fn spawn_rc_mesh(faults: [CustodianFault; 3]) -> (Owner, Vec<std::thread::JoinHandle<std::io::Result<std::collections::HashMap<u64, dark_pcg_custody::revocable_custody::RealmSnapshot>>>>, std::path::PathBuf) {
    let mut e = OsEntropy::open().unwrap();
    let tag: String = e.seed32()[..6].iter().map(|b| format!("{b:02x}")).collect();
    let dir = std::env::temp_dir().join(format!("dpcg-test-{}-{tag}", std::process::id()));
    std::fs::create_dir(&dir).unwrap();
    let handles = (0..3)
        .map(|i| {
            let d = dir.clone();
            let f = faults[i];
            std::thread::spawn(move || Custodian::start_with_fault(i, &d, f)?.serve_with_snapshot())
        })
        .collect();
    let owner = Owner::connect(&dir).unwrap();
    (owner, handles, dir)
}

fn cleanup_rc_dir(dir: &std::path::Path) {
    for i in 0..3 {
        for f in [format!("peer{i}.sock"), format!("owner{i}.sock"), format!("ready{i}")] {
            let _ = std::fs::remove_file(dir.join(f));
        }
    }
    let _ = std::fs::remove_dir(dir);
}

#[test]
fn custody_mesh_revocation_is_counterfactual_and_teeth_hold() {
    let (mut owner, handles, dir) = spawn_rc_mesh([CustodianFault::Honest; 3]);
    let d = 64;
    let ts: Vec<Vec<i64>> = (0..4).map(|j| (0..d).map(|k| ((j * 31 + k * 7) % 255) as i64 - 127).collect()).collect();
    owner.setup(0, d).unwrap();
    owner.setup(1, d).unwrap();
    for (j, t) in ts.iter().enumerate() {
        owner.enroll(0, j as u64, t).unwrap();
        if j != 2 {
            owner.enroll(1, j as u64, t).unwrap();
        }
    }
    let q = ts[2].clone();
    let before = owner.query(0, &q).unwrap().unwrap();
    for (j, s) in &before {
        assert_eq!(*s, ts[*j as usize].iter().zip(&q).map(|(a, b)| a * b).sum::<i64>());
    }
    let proof = owner.revoke(0, 2).unwrap();
    assert!(proof.verify());
    assert!(proof.wire_bytes() < 2048);

    // #falsifier: all-zero proof and every single-byte flip must be rejected.
    assert!(!RevocationProof::from_bytes(&[0u8; REVOCATION_PROOF_BYTES]).unwrap().verify());
    let raw = proof.to_bytes();
    assert_eq!(RevocationProof::from_bytes(&raw).as_ref(), Some(&proof));
    for idx in [0usize, 8, 16, 48, 88, 128, 168, 208, raw.len() - 1] {
        let mut flipped = raw.clone();
        flipped[idx] ^= 1;
        assert!(RevocationProof::from_bytes(&flipped).map_or(true, |p| !p.verify()), "byte {idx} unverified");
    }

    let after = owner.query(0, &q).unwrap().unwrap();
    let fresh = owner.query(1, &q).unwrap().unwrap();
    assert_eq!(after, fresh);
    assert_eq!(after, before.iter().copied().filter(|(j, _)| *j != 2).collect::<Vec<_>>());
    owner.shutdown().unwrap();
    let snaps: Vec<_> = handles.into_iter().map(|h| h.join().unwrap().unwrap()).collect();
    cleanup_rc_dir(&dir);

    let recon = |realm: u64| -> Vec<i64> {
        (0..d)
            .map(|k| field::to_centered(field::add(field::add(snaps[0][&realm].agg[k], snaps[1][&realm].agg[k]), snaps[2][&realm].agg[k])))
            .collect()
    };
    assert_eq!(recon(0), recon(1));
    assert_ne!(snaps[0][&0].agg, snaps[0][&1].agg);
}

#[test]
fn rejects_revocable_custody_rejects_lazy_unrevoked_shares() {
    let (mut owner, handles, dir) = spawn_rc_mesh([CustodianFault::Honest, CustodianFault::LazyRevocation, CustodianFault::Honest]);
    let d = 64;
    let ts: Vec<Vec<i64>> = (0..4).map(|j| (0..d).map(|k| ((j * 17 + k * 5) % 255) as i64 - 127).collect()).collect();
    owner.setup(0, d).unwrap();
    for (j, t) in ts.iter().enumerate() {
        owner.enroll(0, j as u64, t).unwrap();
    }
    let proof = owner.revoke(0, 2).unwrap();
    assert!(!proof.verify(), "lazy unrevoked share must fail StateMacCheck in RevocationProof::verify");
    owner.shutdown().unwrap();
    for h in handles {
        let _ = h.join().unwrap();
    }
    cleanup_rc_dir(&dir);
}

#[test]
fn rejects_revocable_custody_rejects_rushing_forgery() {
    let (mut owner, handles, dir) = spawn_rc_mesh([CustodianFault::Honest, CustodianFault::RushingForgery, CustodianFault::Honest]);
    let d = 32;
    let ts: Vec<Vec<i64>> = (0..3).map(|j| (0..d).map(|k| ((j * 13 + k * 3) % 255) as i64 - 127).collect()).collect();
    owner.setup(0, d).unwrap();
    for (j, t) in ts.iter().enumerate() {
        owner.enroll(0, j as u64, t).unwrap();
    }
    // Rushing party tampers commit-reveal during revoke -> protocol rejects with IO/InvalidData error.
    assert!(owner.revoke(0, 1).is_err(), "rushing forgery must be caught by commit_reveal");
    drop(owner);
    for h in handles {
        let _ = h.join();
    }
    cleanup_rc_dir(&dir);
}

#[test]
fn rejects_revocable_custody_rejects_tampered_query_score() {
    let (mut owner, handles, dir) = spawn_rc_mesh([CustodianFault::Honest, CustodianFault::Honest, CustodianFault::TamperQueryScore]);
    let d = 32;
    let t0: Vec<i64> = (0..d).map(|k| (k as i64 * 5) % 127).collect();
    owner.setup(0, d).unwrap();
    owner.enroll(0, 0, &t0).unwrap();
    assert_eq!(owner.query(0, &t0).unwrap(), None, "tampered query score must be rejected by owner");
    owner.shutdown().unwrap();
    for h in handles {
        let _ = h.join().unwrap();
    }
    cleanup_rc_dir(&dir);
}

#[test]
fn rejects_revocable_custody_rejects_removed_audit_opcode() {
    let (mut owner, handles, dir) = spawn_rc_mesh([CustodianFault::Honest; 3]);
    owner.setup(0, 16).unwrap();
    // Opcode 7 (former cmd::AUDIT) must be rejected by production serve().
    let mut bad = vec![7u8];
    bad.extend_from_slice(&0u64.to_le_bytes());
    assert!(owner.broadcast(bad).is_err(), "removed AUDIT opcode must fail");
    drop(owner);
    for h in handles {
        let _ = h.join();
    }
    cleanup_rc_dir(&dir);
}
