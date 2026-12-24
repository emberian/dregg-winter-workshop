// SPDX-License-Identifier: AGPL-3.0-or-later
use dark_pcg_custody::entropy::OsEntropy;
use dark_pcg_custody::field::{self, Ext5, P61};
use dark_pcg_custody::ggm::{self, GgmKey};
use dark_pcg_custody::erasure_attestation::{erasure_receipt_bytes, ErasureReceipt};

#[test]
fn erasure_receipt_rejects_unreduced_coordinates() {
    let mut bytes = vec![0u8; erasure_receipt_bytes(3)];
    bytes[16] = 3;
    // First limb of custodian 0's pi value (after realm, target, N and its 32-byte commit).
    bytes[49..57].copy_from_slice(&17u64.wrapping_neg().to_le_bytes());
    assert_eq!(ErasureReceipt::try_from_bytes(&bytes), Err(field::DecodeError::UnreducedElement));
}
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
        let a = field::sample_ext5(&mut h);
        let b = field::sample_ext5(&mut h);
        let c = field::sample_ext5(&mut h);
        assert_eq!(a * b, b * a);
        assert_eq!((a * b) * c, a * (b * c));
        assert_eq!(a * (b + c), a * b + a * c);
    }
    let x = Ext5::from_u64s([0, 1, 0, 0, 0]);
    assert_eq!(x * x * x * x * x, Ext5::from_u64s([5, 1, 0, 0, 0]));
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
    let (mut c, pp) = three_custodians();
    let t: [TripleShare; 3] = std::array::from_fn(|i| c[i].triples(&pp, 5).unwrap());
    let alpha = c[0].alpha_share() + c[1].alpha_share() + c[2].alpha_share();
    for k in 0..RING_N {
        let x = sum3([&t[0].x.val, &t[1].x.val, &t[2].x.val], k);
        let y = sum3([&t[0].y.val, &t[1].y.val, &t[2].y.val], k);
        let z = sum3([&t[0].z, &t[1].z, &t[2].z], k);
        assert_eq!(z, field::mul(x, y));
        let m = t[0].x.mac[k] + t[1].x.mac[k] + t[2].x.mac[k];
        assert_eq!(m, alpha.mul_base_u64(x));
    }
    for i in 0..3 {
        assert_eq!(t[i].x.rep.own, t[(i + 1) % 3].x.rep.prev);
    }
    let comp: Vec<Ext3CompanionShare> = (0..3).map(|i| c[i].companion_triples(&pp, 6).unwrap()).collect();
    let session_id = [0x5Au8; 32];
    assert_eq!(sacrifice_check(&mut c, &session_id, &t, comp), Ok(()));
    assert_eq!(c[0].companion_triples(&pp, 6).err(), Some(PcgError::Punctured(6)));
}

#[test]
fn direct_stream_scales_with_exact_len_and_pair_known_auth() {
    let (c, pp) = three_custodians();
    let alpha = c[0].alpha_share() + c[1].alpha_share() + c[2].alpha_share();
    // Works for tiny len = 1 and len > RING_N without truncation waste.
    let small: [AuthShare; 3] = std::array::from_fn(|i| c[i].auth_vector(&pp, 1, 0, 1).unwrap());
    let x = sum3([&small[0].val, &small[1].val, &small[2].val], 0);
    let m = small[0].mac[0] + small[1].mac[0] + small[2].mac[0];
    assert_eq!(m, alpha.mul_base_u64(x));
    let big: [AuthShare; 3] = std::array::from_fn(|i| c[i].auth_vector(&pp, 2, 0, RING_N + 17).unwrap());
    assert_eq!(big[0].val.len(), RING_N + 17);
    // pair_known_auth authenticates a pair-known scalar with zero messages.
    for pair in 0..3 {
        let v = 123_456_789u64;
        let parts: [(u64, Ext5); 3] = std::array::from_fn(|i| c[i].pair_known_auth(pair, v));
        assert_eq!(field::add(field::add(parts[0].0, parts[1].0), parts[2].0), v);
        assert_eq!(parts[0].1 + parts[1].1 + parts[2].1, alpha.mul_base_u64(v));
    }
}

#[test]
fn sacrifice_and_mac_catch_tampering() {
    let (mut c, pp) = three_custodians();
    let mk = |c: &[CustodianPcg; 3], b| -> [TripleShare; 3] {
        std::array::from_fn(|i| c[i].triples_len(&pp, b, 256).unwrap())
    };
    let mk_comp = |c: &[CustodianPcg; 3], b| -> Vec<Ext3CompanionShare> {
        (0..3).map(|i| c[i].companion_triples_ext3(&pp, b, 256).unwrap()).collect()
    };
    let sid1 = [0x11u8; 32];
    let mut t = mk(&c, 9);
    t[1].z[123] = field::add(t[1].z[123], 1);
    let comp10 = mk_comp(&c, 10);
    assert_eq!(sacrifice_check(&mut c, &sid1, &t, comp10), Err(PcgError::TripleCheck));
    // Companion batch 10 is burned even on failed sacrifice!
    assert_eq!(c[1].companion_triples_ext3(&pp, 10, 256).err(), Some(PcgError::Punctured(10)));

    let sid2 = [0x22u8; 32];
    let mut t = mk(&c, 9);
    t[2].x.val[77] = field::add(t[2].x.val[77], 3);
    let comp11 = mk_comp(&c, 11);
    assert_eq!(sacrifice_check(&mut c, &sid2, &t, comp11), Err(PcgError::MacCheck));
    assert_eq!(c[2].companion_triples_ext3(&pp, 11, 256).err(), Some(PcgError::Punctured(11)));
}

#[test]
fn salted_ext3_sacrifice_rejects_rushing_commit_tamper_and_burns_companion_batch() {
    let mut rng = OsEntropy::open().unwrap();
    let session_id = rng.seed32();
    let n_parties = 5usize;
    let mut commits = Vec::with_capacity(n_parties);
    let mut openings = Vec::with_capacity(n_parties);
    for i in 0..n_parties {
        let salt = rng.seed32();
        let coin_share = rng.seed32();
        commits.push(SacrificeCoinCommit::commit(&session_id, i, &salt, &coin_share));
        openings.push(SacrificeCoinOpening {
            party_id: i,
            salt,
            coin_share,
        });
    }
    let (r_ok, _) = verify_sacrifice_commits_and_derive_ext3(&session_id, &commits, &openings)
        .expect("honest salted openings must verify");
    assert_ne!(r_ok, field::Ext3::ZERO);

    // 1) Rushing / tampered coin_share after committing fails with CommitMismatch.
    let mut bad_coin = openings.clone();
    bad_coin[2].coin_share[0] ^= 0x01;
    assert_eq!(
        verify_sacrifice_commits_and_derive_ext3(&session_id, &commits, &bad_coin),
        Err(PcgError::CommitMismatch)
    );

    // 2) Tampered salt fails with CommitMismatch.
    let mut bad_salt = openings.clone();
    bad_salt[0].salt[31] ^= 0x80;
    assert_eq!(
        verify_sacrifice_commits_and_derive_ext3(&session_id, &commits, &bad_salt),
        Err(PcgError::CommitMismatch)
    );

    // 3) Tampered party_id (cross-party replay) fails with CommitMismatch.
    let mut bad_pid = openings.clone();
    bad_pid[1].party_id = 2;
    assert_eq!(
        verify_sacrifice_commits_and_derive_ext3(&session_id, &commits, &bad_pid),
        Err(PcgError::CommitMismatch)
    );

    // 4) Cross-session replay (mismatched session_id) fails with CommitMismatch.
    let mut wrong_session = session_id;
    wrong_session[0] ^= 0xFF;
    assert_eq!(
        verify_sacrifice_commits_and_derive_ext3(&wrong_session, &commits, &openings),
        Err(PcgError::CommitMismatch)
    );

    // 5) Companion batch_id is permanently punctured on every custodian after sacrifice_check,
    //    and companion z / x tampering is caught under 183-bit Ext3 challenges.
    let (mut c, pp) = three_custodians();
    let t: [TripleShare; 3] = std::array::from_fn(|i| c[i].triples_len(&pp, 100, 128).unwrap());
    let comp: Vec<Ext3CompanionShare> = (0..3)
        .map(|i| c[i].companion_triples_ext3(&pp, 101, 128).unwrap())
        .collect();
    assert_eq!(sacrifice_check(&mut c, &session_id, &t, comp), Ok(()));
    for i in 0..3 {
        assert_eq!(
            c[i].companion_triples_ext3(&pp, 101, 128).err(),
            Some(PcgError::Punctured(101))
        );
        assert_eq!(
            c[i].triples_len(&pp, 101, 128).err(),
            Some(PcgError::Punctured(101))
        );
    }
    // Primary batch 100 survives unpunctured!
    let t_still_ok: [TripleShare; 3] = std::array::from_fn(|i| c[i].triples_len(&pp, 100, 128).unwrap());
    let mut bad_comp_z: Vec<Ext3CompanionShare> = (0..3)
        .map(|i| c[i].companion_triples_ext3(&pp, 102, 128).unwrap())
        .collect();
    bad_comp_z[0].z[2][17] = field::add(bad_comp_z[0].z[2][17], 1);
    assert_eq!(
        sacrifice_check(&mut c, &session_id, &t_still_ok, bad_comp_z),
        Err(PcgError::TripleCheck)
    );
    let mut bad_comp_x: Vec<Ext3CompanionShare> = (0..3)
        .map(|i| c[i].companion_triples_ext3(&pp, 103, 128).unwrap())
        .collect();
    bad_comp_x[1].x[1].val[9] = field::add(bad_comp_x[1].x[1].val[9], 5);
    assert_eq!(
        sacrifice_check(&mut c, &session_id, &t_still_ok, bad_comp_x),
        Err(PcgError::MacCheck)
    );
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

fn n_custodians(n_parties: usize, threshold: usize) -> (Vec<CustodianPcg>, PublicParams, Vec<ggm::Seed>) {
    let mut e = OsEntropy::open().unwrap();
    let masks = cnf_subsets(n_parties, threshold).unwrap();
    let subset_seeds: Vec<ggm::Seed> = (0..masks.len()).map(|_| e.seed32()).collect();
    let parties = CustodianPcg::committee_from_subset_seeds(n_parties, threshold, &subset_seeds).unwrap();
    let pp = PublicParams::new(e.seed32());
    (parties, pp, subset_seeds)
}

fn sum_n(shares: &[&[u64]], k: usize) -> u64 {
    shares.iter().fold(0u64, |acc, s| field::add(acc, s[k]))
}

#[test]
fn generalized_cnf_committees_triples_macs_dots_and_sacrifice() {
    for (n_parties, threshold, len) in [
        (3usize, 1usize, 128usize),
        (5, 1, 128),
        (5, 2, 128),
        (7, 1, 128),
        (7, 2, 64),
        (7, 3, 64),
        (64, 1, 16),
    ] {
        let (mut c, pp, _) = n_custodians(n_parties, threshold);
        assert_eq!(c.len(), n_parties);
        let alpha = c.iter().fold(Ext5::ZERO, |acc, p| acc + p.alpha_share());

        let t: Vec<TripleShare> = c.iter().map(|p| p.triples_len(&pp, 11, len).unwrap()).collect();
        let comp12: Vec<Ext3CompanionShare> = c
            .iter()
            .map(|p| p.companion_triples_ext3(&pp, 12, len).unwrap())
            .collect();

        let xs: Vec<&[u64]> = t.iter().map(|s| s.x.val.as_slice()).collect();
        let ys: Vec<&[u64]> = t.iter().map(|s| s.y.val.as_slice()).collect();
        let zs: Vec<&[u64]> = t.iter().map(|s| s.z.as_slice()).collect();
        let mut expected_dot = 0u64;
        for k in 0..len {
            let x = sum_n(&xs, k);
            let y = sum_n(&ys, k);
            let z = sum_n(&zs, k);
            assert_eq!(z, field::mul(x, y), "triple mismatch for ({threshold}, {n_parties}) at {k}");
            let mx = t.iter().fold(Ext5::ZERO, |acc, s| acc + s.x.mac[k]);
            let my = t.iter().fold(Ext5::ZERO, |acc, s| acc + s.y.mac[k]);
            assert_eq!(mx, alpha.mul_base_u64(x), "x MAC mismatch for ({threshold}, {n_parties}) at {k}");
            assert_eq!(my, alpha.mul_base_u64(y), "y MAC mismatch for ({threshold}, {n_parties}) at {k}");
            expected_dot = field::add(expected_dot, z);
        }

        let got_dot = c
            .iter()
            .enumerate()
            .fold(0u64, |acc, (i, p)| field::add(acc, p.dot_share(&t[i].x.rep, &t[i].y.rep, 11, 99).unwrap()));
        assert_eq!(got_dot, expected_dot, "dot_share mismatch for ({threshold}, {n_parties})");

        // Zero-communication authentication of subset-known scalars.
        let n_subsets = cnf_subsets(n_parties, threshold).unwrap().len();
        for pair in [0, n_subsets / 2, n_subsets - 1] {
            let v = 987_654_321u64;
            let parts: Vec<(u64, Ext5)> = c.iter().map(|p| p.pair_known_auth(pair, v)).collect();
            let v_sum = parts.iter().fold(0u64, |acc, (x, _)| field::add(acc, *x));
            let m_sum = parts.iter().fold(Ext5::ZERO, |acc, (_, m)| acc + *m);
            assert_eq!(v_sum, v, "pair_known_auth val for ({threshold}, {n_parties}) subset {pair}");
            assert_eq!(m_sum, alpha.mul_base_u64(v), "pair_known_auth mac for ({threshold}, {n_parties}) subset {pair}");
        }

        // N-party salted Ext3 sacrifice accepts honest triples, burns companion batch, and rejects tampering.
        let sid = [n_parties as u8; 32];
        assert_eq!(sacrifice_check(&mut c, &sid, &t, comp12), Ok(()));
        assert_eq!(
            c[0].companion_triples_ext3(&pp, 12, len).err(),
            Some(PcgError::Punctured(12))
        );

        let mut bad_z: Vec<TripleShare> = c.iter().map(|p| p.triples_len(&pp, 11, len).unwrap()).collect();
        bad_z[n_parties - 1].z[len / 2] = field::add(bad_z[n_parties - 1].z[len / 2], 1);
        let comp13: Vec<Ext3CompanionShare> = c
            .iter()
            .map(|p| p.companion_triples_ext3(&pp, 13, len).unwrap())
            .collect();
        assert_eq!(sacrifice_check(&mut c, &sid, &bad_z, comp13), Err(PcgError::TripleCheck));

        let mut bad_x: Vec<TripleShare> = c.iter().map(|p| p.triples_len(&pp, 11, len).unwrap()).collect();
        bad_x[n_parties / 2].x.val[0] = field::add(bad_x[n_parties / 2].x.val[0], 7);
        let comp14: Vec<Ext3CompanionShare> = c
            .iter()
            .map(|p| p.companion_triples_ext3(&pp, 14, len).unwrap())
            .collect();
        assert_eq!(sacrifice_check(&mut c, &sid, &bad_x, comp14), Err(PcgError::MacCheck));
    }
}

#[test]
fn generalized_cnf_hides_secrets_from_any_t_colluding_custodians() {
    let mut e = OsEntropy::open().unwrap();
    for (n_parties, threshold) in [(5usize, 2usize), (7, 3)] {
        let masks = cnf_subsets(n_parties, threshold).unwrap();
        let seeds: Vec<ggm::Seed> = (0..masks.len()).map(|_| e.seed32()).collect();
        let pp = PublicParams::new(e.seed32());
        let honest = CustodianPcg::committee_from_subset_seeds(n_parties, threshold, &seeds).unwrap();

        // Pick a coalition of size `threshold` (specifically the excluded set of subset `missing_idx`).
        let missing_idx = masks.len() / 2;
        let missing_mask = masks[missing_idx];
        let coalition: Vec<usize> = (0..n_parties).filter(|&p| (missing_mask >> p) & 1 == 0).collect();
        assert_eq!(coalition.len(), threshold);

        // Replace ONLY the unobserved subset's seed; the coalition's entire view must be bit-identical
        // while the global secret and MAC key change completely.
        let mut alt_seeds = seeds.clone();
        alt_seeds[missing_idx] = e.seed32();
        let alt = CustodianPcg::committee_from_subset_seeds(n_parties, threshold, &alt_seeds).unwrap();

        let t_a: Vec<TripleShare> = honest.iter().map(|p| p.triples_len(&pp, 3, 32).unwrap()).collect();
        let t_b: Vec<TripleShare> = alt.iter().map(|p| p.triples_len(&pp, 3, 32).unwrap()).collect();
        for &cid in &coalition {
            assert_eq!(t_a[cid].x.val, t_b[cid].x.val);
            assert_eq!(t_a[cid].x.mac, t_b[cid].x.mac);
            assert_eq!(t_a[cid].y.val, t_b[cid].y.val);
            assert_eq!(t_a[cid].z, t_b[cid].z);
            assert_eq!(honest[cid].alpha_share(), alt[cid].alpha_share());
        }
        let x_a: Vec<u64> = (0..32).map(|k| t_a.iter().fold(0u64, |acc, s| field::add(acc, s.x.val[k]))).collect();
        let x_b: Vec<u64> = (0..32).map(|k| t_b.iter().fold(0u64, |acc, s| field::add(acc, s.x.val[k]))).collect();
        assert_ne!(x_a, x_b);

        // Puncturing batch 3 blocks re-expansion on every custodian while preserving batch 4.
        let mut mut_c = honest;
        let b4_before = mut_c[0].auth_vector(&pp, 4, 0, 16).unwrap().val;
        for p in &mut mut_c {
            p.puncture(3);
            assert!(matches!(p.triples_len(&pp, 3, 16), Err(PcgError::Punctured(3))));
        }
        assert_eq!(mut_c[0].auth_vector(&pp, 4, 0, 16).unwrap().val, b4_before);
    }
}

#[test]
fn cnf_committee_rejects_invalid_parameters() {
    assert_eq!(cnf_subsets(2, 1), Err(PcgError::InvalidCommittee));
    assert_eq!(cnf_subsets(4, 2), Err(PcgError::InvalidCommittee));
    assert_eq!(cnf_subsets(5, 0), Err(PcgError::InvalidCommittee));
    assert_eq!(cnf_subsets(5, 3), Err(PcgError::InvalidCommittee));
    assert_eq!(cnf_subsets(65, 1), Err(PcgError::InvalidCommittee));
    assert_eq!(cnf_subsets(20, 9), Err(PcgError::InvalidCommittee)); // binom(20, 9) > MAX_CNF_SHARES
    assert!(CustodianPcg::committee_from_subset_seeds(5, 1, &[[0u8; 32]; 4]).is_err());
    assert!(CustodianPcg::new_committee(5, 5, 1, &[]).is_err());
}
