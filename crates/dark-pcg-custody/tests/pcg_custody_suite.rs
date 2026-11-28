// SPDX-License-Identifier: Apache-2.0 OR MIT
use dark_pcg_custody::entropy::OsEntropy;
use dark_pcg_custody::field::{self, Ext5, P61};
use dark_pcg_custody::ggm::{self, GgmKey};
use dark_pcg_custody::ntt::Ntt;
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
    // streaming == one-shot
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
    // X^5 = X + 5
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
    // replicated consistency: S_i's expansion is identical at both of its holders
    for i in 0..3 {
        assert_eq!(t[i].x.rep.own, t[(i + 1) % 3].x.rep.prev);
    }
    let t2: [TripleShare; 3] = std::array::from_fn(|i| c[i].triples(&pp, 6).unwrap());
    assert_eq!(sacrifice_check(&c, &t, &t2), Ok(()));
}

#[test]
fn sacrifice_and_mac_catch_tampering() {
    let (c, pp) = three_custodians();
    let mk = |b| -> [TripleShare; 3] { std::array::from_fn(|i| c[i].triples(&pp, b).unwrap()) };
    let mut t = mk(9);
    t[1].z[1234] = field::add(t[1].z[1234], 1);
    assert_eq!(sacrifice_check(&c, &t, &mk(10)), Err(PcgError::TripleCheck));
    let mut t = mk(9);
    t[2].x.val[77] = field::add(t[2].x.val[77], 3);
    assert_eq!(sacrifice_check(&c, &t, &mk(10)), Err(PcgError::MacCheck));
}

#[test]
fn expansion_is_linear_in_the_noise() {
    // x(e + e') = x(e) + x(e') and x(c e) = c x(e): the seed-level homomorphism.
    let (_, pp) = three_custodians();
    let n1 = PublicParams::noise(&[1u8; 32], 0);
    let n2 = PublicParams::noise(&[2u8; 32], 0);
    let merged: Vec<Vec<(usize, u64)>> = (0..LPN_C).map(|k| [n1[k], n2[k]].concat()).collect();
    let sum: Vec<u64> = pp.expand_noise(&n1).iter().zip(&pp.expand_noise(&n2)).map(|(a, b)| field::add(*a, *b)).collect();
    assert_eq!(pp.expand_noise(&merged), sum);
    let c = 987654321u64;
    let scaled: Vec<_> = n1.iter().map(|nk| nk.map(|(p, v)| (p, field::mul(v, c)))).collect();
    let x1 = pp.expand_noise(&n1);
    assert!(pp.expand_noise(&scaled).iter().zip(&x1).all(|(a, b)| *a == field::mul(*b, c)));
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

#[test]
fn dual_lpn_prange_cost_is_large() {
    assert!(prange_log2_iterations() > 120.0);
}

#[test]
fn custody_mesh_revocation_is_counterfactual() {
    use dark_pcg_custody::revocable_custody::{Custodian, Owner, RevocationProof};
    let mut e = OsEntropy::open().unwrap();
    let tag: String = e.seed32()[..6].iter().map(|b| format!("{b:02x}")).collect();
    let dir = std::env::temp_dir().join(format!("dpcg-test-{}-{tag}", std::process::id()));
    std::fs::create_dir(&dir).unwrap();
    let handles: Vec<_> = (0..3)
        .map(|i| {
            let d = dir.clone();
            std::thread::spawn(move || Custodian::start(i, &d).unwrap().serve().unwrap())
        })
        .collect();
    let mut owner = Owner::connect(&dir).unwrap();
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
    let mut bad = proof.pi;
    bad[0][1] = bad[0][1].add(Ext5::ONE);
    assert!(!RevocationProof { commits: proof.commits, pi: bad }.verify());
    let after = owner.query(0, &q).unwrap().unwrap();
    let fresh = owner.query(1, &q).unwrap().unwrap();
    assert_eq!(after, fresh);
    assert_eq!(after, before.iter().copied().filter(|(j, _)| *j != 2).collect::<Vec<_>>());
    let (agg_a, tab_a, sh_a) = owner.audit(0).unwrap();
    let (agg_b, tab_b, sh_b) = owner.audit(1).unwrap();
    assert_eq!(agg_a, agg_b);
    assert_eq!(tab_a, tab_b);
    assert_ne!(sh_a, sh_b);
    owner.shutdown().unwrap();
    for h in handles {
        h.join().unwrap();
    }
    for i in 0..3 {
        for f in [format!("peer{i}.sock"), format!("owner{i}.sock"), format!("ready{i}")] {
            let _ = std::fs::remove_file(dir.join(f));
        }
    }
    std::fs::remove_dir(&dir).unwrap();
}
