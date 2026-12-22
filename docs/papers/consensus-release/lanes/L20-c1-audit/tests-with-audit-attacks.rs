use super::*;
use crate::field::ModCtx;
use crate::ring::{Poly, PolyMat, PolyVec};
use crate::shamir::{RsDecodeError, ShamirCtx};
use pqtr_core::keccak;

fn schoolbook_negacyclic_mul(m: ModCtx, a: &Poly, b: &Poly) -> Poly {
    let mut out = [0u64; RING_DEG];
    for i in 0..RING_DEG {
        for j in 0..RING_DEG {
            let prod = m.mul(a.0[i], b.0[j]);
            if i + j < RING_DEG {
                out[i + j] = m.add(out[i + j], prod);
            } else {
                let idx = i + j - RING_DEG;
                out[idx] = m.sub(out[idx], prod);
            }
        }
    }
    Poly(out)
}

#[test]
fn barrett_ntt_decomp_bitdrop_and_wire_sizes() {
    for params in [
        C1Params::K8_TIGHT_128,
        C1Params::K9_PROVABLE_TIGHT_128,
        C1Params::K10_ACTIVE_V3S_128,
        C1Params::K10_ACTIVE_V3S_N2000,
    ] {
        let ring = RingCtx::new(params);
        let m = ring.m;

        // 1. Barrett exactness at boundary values near q and q^2
        for a in [0, 1, 2, params.q / 2, params.q - 2, params.q - 1] {
            for b in [0, 1, 3, params.q / 3, params.q - 2, params.q - 1] {
                let expected = ((a as u128 * b as u128) % (params.q as u128)) as u64;
                assert_eq!(m.mul(a, b), expected, "Barrett mismatch on {}", params.name);
            }
        }
        assert_eq!(m.mul(params.q - 1, m.inv(params.q - 1).unwrap()), 1);

        // 2. Negacyclic NTT roundtrip and convolution theorem against schoolbook multiplication
        let p_a = ring.sample_uniform_poly(&[b"test-a", params.name.as_bytes()]);
        let p_b = ring.sample_uniform_poly(&[b"test-b", params.name.as_bytes()]);
        assert_eq!(ring.inv_ntt(&ring.ntt(&p_a)), p_a);
        let ntt_prod = ring.inv_ntt(&ring.ntt_mul(&ring.ntt(&p_a), &ring.ntt(&p_b)));
        let sb_prod = schoolbook_negacyclic_mul(m, &p_a, &p_b);
        assert_eq!(ntt_prod, sb_prod, "NTT convolution mismatch on {}", params.name);

        // 3. Decomp_beta exactness & bounds across boundary elements
        let beta = params.beta() as i64;
        let m_dec = params.m_decomp() as i64;
        for &c in &[0, 1, params.beta() / 2, params.beta(), params.q / 2, params.q - 1] {
            let (c0, c1) = m.decomp_beta(c, params.beta_bits);
            assert!(c1.abs() <= beta / 2);
            assert!(c0.abs() <= m_dec);
            let rec = m.add(
                m.mul(m.reduce_u64(params.beta()), m.from_centered(c0)),
                m.from_centered(c1),
            );
            assert_eq!(rec, c);
        }

        // 4. Bit-drop worst-case error <= 2^(nu - 1) INCLUDING top `[q - 2^(nu - 1), q)` wrap bin!
        for nu in [params.nu_b, params.nu_u1, params.nu_u2.max(1), params.nu_v] {
            let half_step = 1i64 << (nu - 1);
            let upper_sym = ((params.q - 1) >> nu) + 1;
            for c in [
                0,
                1,
                (1u64 << (nu - 1)),
                params.q / 2,
                params.q - (1u64 << (nu - 1)),
                params.q - 1,
            ] {
                let d = m.bit_drop(c, nu);
                assert!(d < upper_sym && d < (1u64 << (params.q_bits - nu)));
                let lifted = m.bit_lift(d, nu);
                let err = m.to_centered(m.sub(c, lifted)).abs();
                assert!(err <= half_step, "bit_drop error {} > {}", err, half_step);
            }
        }
    }

    // 5. Exact wire byte sizes documented in `docs/c1/parameters.md`
    assert_eq!(C1Params::K8_TIGHT_128.mpk_bytes(), 61_504);
    assert_eq!(C1Params::K8_TIGHT_128.ct_kem_bytes(), 31_328);
    assert_eq!(C1Params::K8_TIGHT_128.pre_share_bytes(), 13_568);
    assert_eq!(C1Params::K8_TIGHT_128.rel_share_bytes(), 40_704);
    assert_eq!(C1Params::K8_TIGHT_128.rel_compact_bytes(), 27_136);

    assert_eq!(C1Params::K10_ACTIVE_V3S_128.mpk_bytes(), 118_464);
    assert_eq!(C1Params::K10_ACTIVE_V3S_128.ct_kem_bytes(), 47_232);
    assert_eq!(C1Params::K10_ACTIVE_V3S_128.pre_share_bytes(), 19_520);
    assert_eq!(C1Params::K10_ACTIVE_V3S_128.rel_share_bytes(), 58_560);
    assert_eq!(C1Params::K10_ACTIVE_V3S_128.rel_compact_bytes(), 39_040);
}

#[test]
fn bft_honest_round_and_view_timeout_decoupling() {
    let params = C1Params::K10_ACTIVE_V3S_128;
    let ring = RingCtx::new(params);
    let (n, t) = (10usize, 7usize); // f = 3
    let cfg = DkgConfig::standard(n, t);
    let dkg = run_dkg_v3s(&ring, &cfg, n, &[0x11; 32]).unwrap();
    assert_eq!(dkg.accepted_dealers.len(), n);

    // Verify MasterPubKey roundtrip serialization
    let mpk_bytes = dkg.mpk.to_bytes(params);
    assert_eq!(mpk_bytes.len(), params.mpk_bytes());
    assert_eq!(MasterPubKey::from_bytes(params, &mpk_bytes).unwrap(), dkg.mpk);

    let mut cluster = BftCluster::from_dkg(ring.clone(), n, t, dkg);
    let prep0 = run_prep_v3s(
        &ring,
        &cfg,
        0,
        4,
        PerturbationMode::StandardK1,
        &[0x22; 32],
    )
    .unwrap();
    let prep1 = run_prep_v3s(
        &ring,
        &cfg,
        1,
        4,
        PerturbationMode::StandardK1,
        &[0x23; 32],
    )
    .unwrap();
    cluster.install_prep(prep0);
    cluster.install_prep(prep1);

    // Offline sender encrypts to arbitrary semantic identity WITHOUT knowing which view finalizes!
    let id = b"chain-1/height-4200/condition-sha3-deadbeef";
    let msg = b"registration-free post-quantum threshold release payload";
    let aad = b"tx-header-v1";
    let ct = encrypt(&ring, &cluster.mpk, id, msg, aad, [0x55; 32]);
    assert_eq!(ct.kem_bytes.len(), params.ct_kem_bytes());

    // View 0 (`pi = 0`) partially runs `Pre` on a different proposal and times out -> burned & zeroized!
    let bh_view0 = keccak(&[b"block-view-0"]);
    let _ = cluster.nodes[0]
        .produce_pre_share(&ring, &cluster.mpk, 0, bh_view0, b"aborted-id")
        .unwrap();
    cluster.timeout_view(0);
    assert_eq!(
        cluster.nodes[0].produce_pre_share(&ring, &cluster.mpk, 0, bh_view0, id),
        Err(C1Error::SlotAlreadyUsedOrBurned)
    );

    // View 1 (`pi = 1`) finalizes `id` under `C1-Commit` using subset `[1, 2, 4, 5, 7, 8, 9]` (7 of 10)
    let bh_view1 = keccak(&[b"block-view-1"]);
    let quorum = [1usize, 2, 4, 5, 7, 8, 9];
    let (cert, _pre_shares) = cluster
        .finalize_identity(C1PreMode::Commit, 1, bh_view1, id, &quorum)
        .unwrap();

    // A DIFFERENT 7-validator subset `[0, 2, 3, 4, 6, 8, 9]` releases post-finality without knowing co-releasers!
    // (Notice parties 0, 3, 6 did NOT even participate in `Pre`!)
    let releasers = [0usize, 2, 3, 4, 6, 8, 9];
    let rel_shares = cluster.collect_releases(&cert, &releasers).unwrap();

    // Perturbation slot `pi = 1` is immediately zeroized after `Rel`: second release attempt must fail!
    assert_eq!(
        cluster.nodes[0].release_on_finality(&ring, &cluster.mpk, &cert, t),
        Err(C1Error::SlotAlreadyUsedOrBurned)
    );

    let (id_key, _) = combine_release_shares(
        &ring,
        &cluster.mpk,
        n,
        t,
        id,
        &cert.w_id,
        &rel_shares,
        None,
    )
    .unwrap();
    let opened = decrypt(&ring, &cluster.mpk, id, &id_key, &ct, aad).unwrap();
    assert_eq!(opened, msg);
}

/// Non-vacuous Mutation Test `M-Shamir` (closing Audit `P1-3`):
/// Tests actual algebraic `(t - 1)`-share interpolation (bypassing the outer length guard!),
/// proving that honest degree `t - 1` produces uniform garbage that fails `key_valid` and `decrypt`,
/// whereas mutating `shamir_degree` to `t - 2` allows `t - 1` shares to reconstruct the exact key and decrypt!
#[test]
fn mutation_m_shamir_t_minus_1_algebraic_privacy() {
    let params = C1Params::K8_TIGHT_128;
    let ring = RingCtx::new(params);
    let (n, t) = (10usize, 7usize);
    let id = b"privacy-challenge-id";
    let msg = b"top-secret-payload";

    // Helper: bypass length check and interpolate `(z0, z1, z3)` directly from `t - 1 = 6` shares!
    let try_algebraic_t_minus_1 = |cfg: &DkgConfig| -> Result<Vec<u8>, C1Error> {
        let dkg = run_dkg_v3s(&ring, cfg, 4, &[0x31; 32]).unwrap();
        let prep = run_prep_v3s(&ring, cfg, 0, 4, PerturbationMode::StandardK1, &[0x32; 32]).unwrap();
        let mut cluster = BftCluster::from_dkg(ring.clone(), n, t, dkg);
        cluster.install_prep(prep);

        let ct = encrypt(&ring, &cluster.mpk, id, msg, b"", [0x33; 32]);
        let all_t: Vec<usize> = (0..t).collect();
        let (cert, _) = cluster
            .finalize_identity(C1PreMode::Commit, 0, [0x44; 32], id, &all_t)
            .unwrap();
        // Adversary obtains only `t - 1 = 6` release shares!
        let sub_t_minus_1: Vec<usize> = (0..(t - 1)).collect();
        let rels = cluster.collect_releases(&cert, &sub_t_minus_1).unwrap();

        // 1. Public `combine_release_shares` rejects `< t` shares
        assert_eq!(
            combine_release_shares(&ring, &cluster.mpk, n, t, id, &cert.w_id, &rels, None),
            Err(C1Error::InsufficientShares {
                have: t - 1,
                need: t
            })
        );

        // 2. Non-vacuous check: run Lagrange interpolation directly on the `t - 1` shares!
        let shamir = ShamirCtx::new(params, n, t);
        let dim = params.dim();
        let flat_rows: Vec<Vec<u64>> = rels
            .iter()
            .map(|s| {
                let mut row = Vec::with_capacity(3 * dim);
                for p in s.z0.0.iter().chain(s.z1.0.iter()).chain(s.z3.0.iter()) {
                    row.extend_from_slice(&p.0);
                }
                row
            })
            .collect();
        let refs: Vec<&[u64]> = flat_rows.iter().map(|r| r.as_slice()).collect();
        let cand = shamir
            .interpolate_subset_at_zero(&sub_t_minus_1, &refs)
            .unwrap();
        let parse_vec = |slice: &[u64]| -> PolyVec {
            PolyVec(
                slice
                    .chunks_exact(RING_DEG)
                    .map(|c| {
                        let mut arr = [0u64; RING_DEG];
                        arr.copy_from_slice(c);
                        Poly(arr)
                    })
                    .collect(),
            )
        };
        let z1 = parse_vec(&cand[dim..2 * dim]);
        let z3 = parse_vec(&cand[2 * dim..]);
        let (c0, _) = decompose_syndrome_target(&ring, &cluster.mpk, &cert.w_id);
        let hat_a = ring.expand_hat_a(&cluster.mpk.rho_a);
        let hat_b = cluster.mpk.expand_hat_b_lifted_ntt(&ring);
        let h2 = ring.expand_h2(id);
        let t_pub = ring.expand_t_pub(&cluster.mpk.rho_t);
        let az1 = ring.inv_ntt_vec(&ring.ntt_mat_vec_mul(&hat_a, &ring.ntt_vec(&z1)));
        let bc0 = ring.inv_ntt_vec(&ring.ntt_mat_vec_mul(&hat_b, &ring.ntt_vec(&c0)));
        let hz3 = ring.inv_ntt_vec(&ring.ntt_mat_vec_mul(&h2, &ring.ntt_vec(&z3)));
        let z_full_0 = ring.vec_sub(&t_pub, &ring.vec_add(&az1, &ring.vec_add(&bc0, &hz3)));
        let cand_key = IdentityKey {
            z_full_0,
            z1,
            c0,
            z3,
        };
        decrypt(&ring, &cluster.mpk, id, &cand_key, &ct, b"")
    };

    // Real mechanism (`shamir_degree = t - 1 = 6`): `(t - 1)`-interpolation has norm ~ q/2 >> B_z -> REJECTED!
    let honest_cfg = DkgConfig::standard(n, t);
    assert_eq!(
        try_algebraic_t_minus_1(&honest_cfg),
        Err(C1Error::IdentityKeyNormExceeded)
    );

    // Mutated mechanism (`shamir_degree = t - 2 = 5`): `(t - 1)`-interpolation SUCCEEDS, proving non-vacuity!
    let mut mutated_cfg = DkgConfig::standard(n, t);
    mutated_cfg.shamir_degree = t - 2;
    assert_eq!(try_algebraic_t_minus_1(&mutated_cfg).unwrap(), msg);
}

/// Non-vacuous Mutation Test `M-V3S`:
/// Oversized dealer secrets and corrupted recipient openings are disqualified by V3S,
/// whereas disabling `enforce_v3s_norm` lets the oversized malicious dealer slip into `accepted_dealers`.
#[test]
fn mutation_m_v3s_rejects_oversized_and_corrupt_dealers() {
    let params = C1Params::K8_TIGHT_128;
    let ring = RingCtx::new(params);
    let (n, t) = (7usize, 5usize);

    let mut cfg = DkgConfig::standard(n, t);
    cfg.faults = vec![
        DealerFault::OversizedSecret {
            dealer: 1,
            scale_factor: 64,
        },
        DealerFault::CorruptRecipientOpening {
            dealer: 3,
            victim_party: 5,
        },
    ];

    let dkg_enforced = run_dkg_v3s(&ring, &cfg, 5, &[0x61; 32]).unwrap();
    assert_eq!(dkg_enforced.rejected_dealers, vec![1, 3]);
    assert_eq!(dkg_enforced.accepted_dealers, vec![0, 2, 4]);

    // Mutation: disable V3S norm check -> oversized dealer 1 is erroneously accepted!
    cfg.enforce_v3s_norm = false;
    let dkg_mutated = run_dkg_v3s(&ring, &cfg, 5, &[0x61; 32]).unwrap();
    assert_eq!(dkg_mutated.rejected_dealers, vec![3]);
    assert!(dkg_mutated.accepted_dealers.contains(&1));
}

/// Non-vacuous Mutation Test `M-Commit`:
/// Executes §1.1 Attack 1 live at `(n, f, t) = (100, 33, 67)` against uncommitted `C1-Plain`
/// (succeeding in forging a `67`-precommit finality cert on steered `c_0^*` and killing decryption!),
/// and shows `C1-Commit` (`Prevote` hash commitments) blocks the attack completely!
#[test]
fn mutation_m_commit_blocks_attack1_rushing_poison_at_n100() {
    let params = C1Params::K8_TIGHT_128;
    let ring = RingCtx::new(params);
    let (n, t, f) = (100usize, 67usize, 33usize);
    let (dkg, _) = run_dkg_fast_honest(&ring, n, t, n, &[0x71; 32]).unwrap();
    let (prep, _) =
        run_prep_fast_honest(&ring, n, t, 0, f + 1, PerturbationMode::StandardK1, &[0x72; 32])
            .unwrap();

    let mut cluster = BftCluster::from_dkg(ring.clone(), n, t, dkg);
    cluster.install_prep(prep);

    let id = b"block-100-target";
    let bh = [0x88; 32];
    let _ct = encrypt(&ring, &cluster.mpk, id, b"victim-tx", b"", [0x73; 32]);

    // Adversary picks steered `c_0^* = (1, 0, ..., 0)`
    let mut steered_polys = vec![Poly::default(); params.k];
    steered_polys[0].0[0] = 1;
    let steered_c0 = PolyVec(steered_polys);

    // 1. Against `C1-Plain` (no Prevote commitment), 33 rushing Byzantine validators forge a 67-signer
    //    FinalityCert on `w'_id = t_pub - beta * steered_c0`, forcing `(c_0, c_1) = (steered_c0, 0)`!
    let (forged_cert, w_true) =
        attack1_rushing_syndrome_poison_plain(&mut cluster, 0, bh, id, &steered_c0).unwrap();
    assert_eq!(forged_cert.signers.len(), t);
    assert_ne!(forged_cert.w_id, w_true);
    let (c0_forced, _) = decompose_syndrome_target(&ring, &cluster.mpk, &forged_cert.w_id);
    assert_eq!(c0_forced, steered_c0);

    // Honest validators `[0..67)` release under `forged_cert`, permanently breaking `combine_release_shares`!
    let honest_all: Vec<usize> = (0..t).collect();
    let poisoned_rels = cluster.collect_releases(&forged_cert, &honest_all).unwrap();
    assert_eq!(
        combine_release_shares(
            &ring,
            &cluster.mpk,
            n,
            t,
            id,
            &forged_cert.w_id,
            &poisoned_rels,
            None,
        ),
        Err(C1Error::FirstBlockBitdropMismatch)
    );

    // 2. Against `C1-Commit` (slot `pi = 1`), `PrevoteQc` locks 32-byte commitments BEFORE reveals:
    //    any post-reveal substitution of `omega'_j != omega_j` fails commitment check!
    let (prep1, _) =
        run_prep_fast_honest(&ring, n, t, 1, f + 1, PerturbationMode::StandardK1, &[0x74; 32])
            .unwrap();
    cluster.install_prep(prep1);
    let voter_set: Vec<usize> = (0..34).chain(67..100).collect(); // 34 honest + 33 Byzantine = 67
    let mut pre_shares = Vec::with_capacity(t);
    for &p in &voter_set {
        pre_shares.push(
            cluster.nodes[p]
                .produce_pre_share(&ring, &cluster.mpk, 1, bh, id)
                .unwrap(),
        );
    }
    let locked_qc = PrevoteQc {
        pi: 1,
        bh,
        id: id.to_vec(),
        commitments: pre_shares
            .iter()
            .map(|ps| (ps.party, ps.prevote_commitment(params)))
            .collect(),
    };
    // Rushing Byzantine party 99 tries to swap its `omega` after seeing honest reveals:
    let mut substituted = pre_shares.clone();
    substituted.last_mut().unwrap().omega.0[0].0[0] ^= 1;
    let verified_count = substituted
        .iter()
        .filter(|ps| {
            locked_qc
                .commitments
                .iter()
                .any(|&(p, cmt)| p == ps.party && ps.prevote_commitment(params) == cmt)
        })
        .count();
    assert_eq!(verified_count, t - 1); // Drops below quorum `t = 67` -> forged precommit blocked!
}

/// Non-vacuous Mutation Test `M-Parity` & `M-RS` at `(n, f, t) = (100, 33, 67)`:
/// 1. 33 non-kernel corrupted shares SUCCEED with `VerParity` and FAIL when `VerParity` is disabled (`33 > 16`);
/// 2. 16 kernel-preserving corrupted shares (which PASS `VerParity`!) are corrected by Berlekamp-Welch RS;
/// 3. 17 kernel-preserving corrupted shares are cleanly rejected (`TooManyErrors`).
#[test]
fn mutation_m_parity_and_rs_bounds_at_n100() {
    let params = C1Params::K8_TIGHT_128;
    let ring = RingCtx::new(params);
    let (n, t, f) = (100usize, 67usize, 33usize);
    let (dkg, _) = run_dkg_fast_honest(&ring, n, t, n, &[0x81; 32]).unwrap();
    let (prep, _) =
        run_prep_fast_honest(&ring, n, t, 0, f + 1, PerturbationMode::StandardK1, &[0x82; 32])
            .unwrap();
    let mut cluster = BftCluster::from_dkg(ring.clone(), n, t, dkg);
    cluster.install_prep(prep);

    let id = b"robustness-n100";
    let msg = b"byzantine-resilient-release";
    let ct = encrypt(&ring, &cluster.mpk, id, msg, b"", [0x83; 32]);

    let all_parties: Vec<usize> = (0..n).collect();
    let (cert, pre_shares) = cluster
        .finalize_identity(C1PreMode::Commit, 0, [0x84; 32], id, &all_parties)
        .unwrap();
    let clean_rels = cluster.collect_releases(&cert, &all_parties).unwrap();

    // Case 1: 33 non-kernel corruptions (full BFT fault budget `f = 33`)
    let mut non_kern_33 = clean_rels.clone();
    for rel in &mut non_kern_33[0..33] {
        corrupt_release_non_kernel(&ring, rel);
    }
    // With `VerParity`: all 33 corrupted shares discarded as erasures -> 67 clean shares remain -> SUCCEEDS!
    let (key_ok, _) = combine_release_shares(
        &ring,
        &cluster.mpk,
        n,
        t,
        id,
        &cert.w_id,
        &non_kern_33,
        Some((&cluster.vks, &pre_shares)),
    )
    .unwrap();
    assert_eq!(decrypt(&ring, &cluster.mpk, id, &key_ok, &ct, b"").unwrap(), msg);

    // Mutation `M-Parity` (disable `VerParity`): 33 errors > unique RS radius 16 -> FAILS!
    assert_eq!(
        combine_release_shares(&ring, &cluster.mpk, n, t, id, &cert.w_id, &non_kern_33, None),
        Err(C1Error::RsDecodeFailed(RsDecodeError::TooManyErrors))
    );

    // Case 2: 16 kernel-preserving corruptions (PASS `VerParity`!) -> Berlekamp-Welch corrects all 16!
    let mut kern_16 = clean_rels.clone();
    for (idx, rel) in kern_16[0..16].iter_mut().enumerate() {
        corrupt_release_kernel_preserving(&ring, &cluster.mpk, rel, idx as u64 + 1);
        assert!(verify_parity(
            &ring,
            &cluster.mpk,
            &cluster.vks[rel.party],
            &pre_shares[rel.party].omega,
            &cert.w_id,
            rel,
        ));
    }
    let (key_rs16, _) = combine_release_shares(
        &ring,
        &cluster.mpk,
        n,
        t,
        id,
        &cert.w_id,
        &kern_16,
        Some((&cluster.vks, &pre_shares)),
    )
    .unwrap();
    assert_eq!(key_rs16, key_ok);
    assert_eq!(
        decrypt(&ring, &cluster.mpk, id, &key_rs16, &ct, b"").unwrap(),
        msg
    );

    // Case 3: 17 kernel-preserving corruptions (exceeds `floor((100 - 67)/2) = 16`) -> REJECTED!
    let mut kern_17 = kern_16;
    corrupt_release_kernel_preserving(&ring, &cluster.mpk, &mut kern_17[16], 999);
    assert_eq!(
        combine_release_shares(
            &ring,
            &cluster.mpk,
            n,
            t,
            id,
            &cert.w_id,
            &kern_17,
            Some((&cluster.vks, &pre_shares)),
        ),
        Err(C1Error::RsDecodeFailed(RsDecodeError::TooManyErrors))
    );
}

/// Non-vacuous Mutation Test `M-FO-Consistency` (closing Audit `P1-2`):
/// 1. Disjoint `t`-subsets produce byte-identical `IdentityKey`s and identical accept/reject decisions;
/// 2. Perturbing `u_0` by 1 LSB (re-computing the outer AEAD body under the same `aead_key` as a
///    malicious sender!) is ACCEPTED when `enforce_fo_check = false`, and REJECTED (`FoReencryptionMismatch`)
///    when `enforce_fo_check = true`!
#[test]
fn mutation_m_fo_reencryption_consistency() {
    let params = C1Params::K8_TIGHT_128;
    let ring = RingCtx::new(params);
    let (n, t) = (10usize, 7usize);
    let cfg = DkgConfig::standard(n, t);
    let dkg = run_dkg_v3s(&ring, &cfg, 4, &[0x91; 32]).unwrap();
    let prep = run_prep_v3s(&ring, &cfg, 0, 4, PerturbationMode::StandardK1, &[0x92; 32]).unwrap();
    let mut cluster = BftCluster::from_dkg(ring.clone(), n, t, dkg);
    cluster.install_prep(prep);

    let id = b"fo-consistency-id";
    let all_n: Vec<usize> = (0..n).collect();
    let (cert, _) = cluster
        .finalize_identity(C1PreMode::Commit, 0, [0x93; 32], id, &all_n)
        .unwrap();
    let rels = cluster.collect_releases(&cert, &all_n).unwrap();

    // Disjoint/distinct `t`-subsets reconstruct byte-identical `IdentityKey`!
    let (key_sub1, _) =
        combine_release_shares(&ring, &cluster.mpk, n, t, id, &cert.w_id, &rels[0..t], None)
            .unwrap();
    let (key_sub2, _) =
        combine_release_shares(&ring, &cluster.mpk, n, t, id, &cert.w_id, &rels[3..3 + t], None)
            .unwrap();
    assert_eq!(key_sub1, key_sub2);

    // Malicious sender crafts a non-canonical ciphertext: perturbs `u_0[0][0]` by +1 and seals valid AEAD body
    let fo_seed = [0x94; 32];
    let honest_ct = encrypt(&ring, &cluster.mpk, id, b"malleated", b"", fo_seed);
    let (mut u0, u1, u2, v) = crate::pack::unpack_ct_kem(params, &honest_ct.kem_bytes).unwrap();
    u0.0[0].0[0] = ring.m.add(u0.0[0].0[0], 1);
    let bad_kem = crate::pack::pack_ct_kem(params, &u0, &u1, &u2, &v);
    let mpk_digest = cluster.mpk.digest(params);
    let mut out = [0u8; 96];
    pqtr_core::shake256(
        &[
            b"pqtr/c1/fo",
            &mpk_digest,
            &(id.len() as u64).to_le_bytes(),
            id,
            &fo_seed,
        ],
        &mut out,
    );
    let aead_key: [u8; 32] = out[..32].try_into().unwrap();
    let ad = keccak(&[
        b"pqtr/c1/aead-ad",
        &mpk_digest,
        &(id.len() as u64).to_le_bytes(),
        id,
        &bad_kem,
        &0u64.to_le_bytes(),
        b"",
    ]);
    let bad_body = pqtr_core::body::seal(&aead_key, &ad, b"malleated").unwrap();
    let malformed_ct = Ciphertext {
        kem_bytes: bad_kem,
        body: bad_body,
    };

    // With FO check enabled: deterministically REJECTED across all subsets!
    assert_eq!(
        decrypt(&ring, &cluster.mpk, id, &key_sub1, &malformed_ct, b""),
        Err(C1Error::FoReencryptionMismatch)
    );
    assert_eq!(
        decrypt(&ring, &cluster.mpk, id, &key_sub2, &malformed_ct, b""),
        Err(C1Error::FoReencryptionMismatch)
    );

    // Without FO check (mutated): erroneously ACCEPTED, proving non-vacuity!
    assert_eq!(
        decrypt_with_options(&ring, &cluster.mpk, id, &key_sub1, &malformed_ct, b"", false)
            .unwrap(),
        b"malleated"
    );
}

/// Non-vacuous Attack & Defense Test `M-Fork` (§3.2 Attack 3):
/// 1. Under `StandardK1` (`K = 1`), `k = 8` equivocating 2-way forks (`|C| >= f + 1`) leak the EXACT
///    integer master trapdoor `(S', S)`, allowing full decryption of an UNRELEASED challenge identity
///    `id^*` with ZERO validator shares!
/// 2. Under `ForkResilientK2` (`C1-Fork2`, `K = 2`), the exact same `k = 8` 2-way fork fails completely
///    to recover `(S', S)` (`IdentityKeyNormExceeded`), protecting all unreleased identities!
#[test]
fn mutation_m_fork_k8_master_key_recovery_and_fork2_defense() {
    let params = C1Params::K8_TIGHT_128;
    let ring = RingCtx::new(params);
    let (n, t) = (10usize, 7usize); // f = 3, equivocating fork requires |C| >= 2*7 - 10 = 4 = f + 1!
    let k = params.k; // 8

    let cfg = DkgConfig::standard(n, t);
    let dkg = run_dkg_v3s(&ring, &cfg, 4, &[0xa1; 32]).unwrap();

    // Reconstruct true `(S', S)` in test harness solely to assert byte-exact equality with Attack 3's recovery!
    let shamir = ShamirCtx::new(params, n, t);
    let parties_t: Vec<usize> = (0..t).collect();
    let true_s = {
        let rows: Vec<Vec<u64>> = dkg.sks[..t]
            .iter()
            .map(|sk| {
                let mut v = Vec::new();
                for p in &sk.s.entries {
                    v.extend_from_slice(&p.0);
                }
                v
            })
            .collect();
        let refs: Vec<&[u64]> = rows.iter().map(|r| r.as_slice()).collect();
        let flat = shamir.interpolate_subset_at_zero(&parties_t, &refs).unwrap();
        PolyMat {
            rows: k,
            cols: k,
            entries: flat
                .chunks_exact(RING_DEG)
                .map(|c| {
                    let mut a = [0u64; RING_DEG];
                    a.copy_from_slice(c);
                    Poly(a)
                })
                .collect(),
        }
    };

    let unreleased_id = b"future-unreleased-height-999999";
    let secret_msg = b"unreleased-ciphertext-broken-by-8-block-fork!";
    let challenge_ct = encrypt(&ring, &dkg.mpk, unreleased_id, secret_msg, b"", [0xa2; 32]);

    let mut cluster = BftCluster::from_dkg(ring.clone(), n, t, dkg);

    // --- Part A: StandardK1 (`K = 1`) -> 8 forked slots recover EXACT `S` and decrypt `challenge_ct`! ---
    let mut forks_k1 = Vec::with_capacity(k);
    for slot in 0..(k as u64) {
        let seed_b = [0xb0 + (slot as u8); 32];
        let prep = run_prep_v3s(&ring, &cfg, slot, 4, PerturbationMode::StandardK1, &seed_b).unwrap();
        let id_a = format!("fork-slot-{slot}-branch-A");
        let id_b = format!("fork-slot-{slot}-branch-B");
        forks_k1.push(
            simulate_equivocating_fork_on_slot(&mut cluster, &prep, id_a.as_bytes(), id_b.as_bytes())
                .unwrap(),
        );
    }
    let (rec_s_prime_k1, rec_s_k1) =
        attack3_k_fork_recover_master_trapdoor(&ring, &forks_k1).unwrap();
    assert_eq!(rec_s_k1, true_s, "8-fork attack must recover exact integer matrix S");

    let forged_key = extract_identity_key_from_trapdoor(
        &ring,
        &cluster.mpk,
        &rec_s_prime_k1,
        &rec_s_k1,
        unreleased_id,
        &[0xc1; 32],
    )
    .unwrap();
    assert_eq!(
        decrypt(&ring, &cluster.mpk, unreleased_id, &forged_key, &challenge_ct, b"").unwrap(),
        secret_msg
    );

    // --- Part B: ForkResilientK2 (`C1-Fork2`, `K = 2`) -> 2-way forks fail to recover `(S', S)`! ---
    let mut forks_k2 = Vec::with_capacity(k);
    for slot in 100..(100 + k as u64) {
        let seed_b = [0xd0 + ((slot - 100) as u8); 32];
        let prep =
            run_prep_v3s(&ring, &cfg, slot, 4, PerturbationMode::ForkResilientK2, &seed_b).unwrap();
        let id_a = format!("fork2-slot-{slot}-branch-A");
        let id_b = format!("fork2-slot-{slot}-branch-B");
        forks_k2.push(
            simulate_equivocating_fork_on_slot(&mut cluster, &prep, id_a.as_bytes(), id_b.as_bytes())
                .unwrap(),
        );
    }
    if let Ok((cand_sp_k2, cand_s_k2)) = attack3_k_fork_recover_master_trapdoor(&ring, &forks_k2) {
        assert_ne!(cand_s_k2, true_s);
        assert_eq!(
            extract_identity_key_from_trapdoor(
                &ring,
                &cluster.mpk,
                &cand_sp_k2,
                &cand_s_k2,
                unreleased_id,
                &[0xc2; 32],
            ),
            Err(C1Error::IdentityKeyNormExceeded)
        );
    }
}

/// AUDIT (L20): C1-Fork2's monomial shift uses only 8 bits of keccak(id). Two forked outcomes whose
/// ids collide on that byte (256 grinding tries) collapse K=2 to K=1, and Attack 3 recovers S exactly.
#[test]
fn audit_fork2_shift_collision_grinding_recovers_s() {
    let params = C1Params::K8_TIGHT_128;
    let ring = RingCtx::new(params);
    let (n, t) = (10usize, 7usize);
    let k = params.k;
    let cfg = DkgConfig::standard(n, t);
    let dkg = run_dkg_v3s(&ring, &cfg, 4, &[0xa1; 32]).unwrap();
    let shamir = ShamirCtx::new(params, n, t);
    let parties_t: Vec<usize> = (0..t).collect();
    let rows: Vec<Vec<u64>> = dkg.sks[..t]
        .iter()
        .map(|sk| sk.s.entries.iter().flat_map(|p| p.0.iter().copied()).collect())
        .collect();
    let refs: Vec<&[u64]> = rows.iter().map(|r| r.as_slice()).collect();
    let flat = shamir.interpolate_subset_at_zero(&parties_t, &refs).unwrap();
    let true_s = PolyMat {
        rows: k,
        cols: k,
        entries: flat
            .chunks_exact(RING_DEG)
            .map(|c| {
                let mut a = [0u64; RING_DEG];
                a.copy_from_slice(c);
                Poly(a)
            })
            .collect(),
    };
    let shift = |id: &[u8]| (pqtr_core::keccak(&[b"pqtr/c1/fork2-monomial", id])[0] as usize) & 255;
    let mut cluster = BftCluster::from_dkg(ring.clone(), n, t, dkg);
    let mut forks = Vec::new();
    let mut tries_total = 0usize;
    for slot in 200..(200 + k as u64) {
        let id_a = format!("grind-slot-{slot}-A");
        let target = shift(id_a.as_bytes());
        let mut ctr = 0u64;
        let id_b = loop {
            let cand = format!("grind-slot-{slot}-B-{ctr}");
            ctr += 1;
            if shift(cand.as_bytes()) == target {
                break cand;
            }
        };
        tries_total += ctr as usize;
        let seed_b = [0xe0 + ((slot - 200) as u8); 32];
        let prep =
            run_prep_v3s(&ring, &cfg, slot, 4, PerturbationMode::ForkResilientK2, &seed_b).unwrap();
        forks.push(
            simulate_equivocating_fork_on_slot(&mut cluster, &prep, id_a.as_bytes(), id_b.as_bytes())
                .unwrap(),
        );
    }
    eprintln!("AUDIT grinding tries over {k} slots: {tries_total}");
    let (_sp, s_rec) = attack3_k_fork_recover_master_trapdoor(&ring, &forks).unwrap();
    assert_eq!(s_rec, true_s, "Fork2 with colliding monomial shift must leak S exactly");
}

/// AUDIT (L20): `finalize_dkg_from_agg_shares` interpolates P_B(0) from the first t broadcast vk_i
/// with no consistency check. One corrupt validator j among them, rushing after the honest vk_i,
/// picks vk_j so that P_B(0) = hat_A T + T' for its OWN short (T, T'), and then holds a Plover
/// trapdoor for the resulting mpk: it extracts identity keys and decrypts with zero honest shares.
#[test]
fn audit_dkg_single_corrupt_vk_hijacks_master_key() {
    use crate::gauss::{GaussianSampler, ShakeRng};
    let params = C1Params::K8_TIGHT_128;
    let ring = RingCtx::new(params);
    let (n, t) = (10usize, 7usize);
    let k = params.k;
    let (dkg, _) = run_dkg_fast_honest(&ring, n, t, n, &[0x5a; 32]).unwrap();
    let shamir = ShamirCtx::new(params, n, t);
    let first_t: Vec<usize> = (0..t).collect();
    let flat_vk = |vk: &crate::ring::NttMat| -> Vec<u64> {
        vk.entries.iter().flat_map(|p| p.0.iter().copied()).collect()
    };
    let mut vk_rows: Vec<Vec<u64>> = dkg.vks[..t].iter().map(|v| flat_vk(&v.vk_ntt)).collect();
    let refs: Vec<&[u64]> = vk_rows.iter().map(|r| r.as_slice()).collect();
    let pb0 = shamir.interpolate_subset_at_zero(&first_t, &refs).unwrap();
    // Adversary's own short trapdoor.
    let mut rng = ShakeRng::from_parts(&[b"audit-adv-trapdoor"]);
    let samp = GaussianSampler::new(params.sigma_s_deal);
    let t_prime = samp.sample_mat(ring.m, k, k, &mut rng);
    let t_mat = samp.sample_mat(ring.m, k, k, &mut rng);
    let hat_a = ring.expand_hat_a(&dkg.mpk.rho_a);
    let a_t = ring.ntt_mat_mul(&hat_a, &ring.ntt_mat(&t_mat));
    let tp_ntt = ring.ntt_mat(&t_prime);
    let target: Vec<u64> = a_t
        .entries
        .iter()
        .zip(&tp_ntt.entries)
        .flat_map(|(x, y)| (0..RING_DEG).map(move |i| (x.0[i], y.0[i])))
        .map(|(x, y)| ring.m.add(x, y))
        .collect();
    // Corrupt party j = t-1 rewrites its vk so the interpolation hits `target`.
    let j = t - 1;
    let lam = shamir.lagrange_weights_at_zero(&first_t).unwrap();
    let lam_j_inv = ring.m.inv(lam[j]).unwrap();
    for (idx, v) in vk_rows[j].iter_mut().enumerate() {
        let diff = ring.m.sub(target[idx], pb0[idx]);
        *v = ring.m.add(*v, ring.m.mul(lam_j_inv, diff));
    }
    let refs2: Vec<&[u64]> = vk_rows.iter().map(|r| r.as_slice()).collect();
    let pb0_new = shamir.interpolate_subset_at_zero(&first_t, &refs2).unwrap();
    assert_eq!(pb0_new, target);
    // mpk exactly as finalize_dkg_from_agg_shares derives it from P_B(0).
    let pb0_coeff = ring.inv_ntt_mat(&crate::ring::NttMat {
        rows: k,
        cols: k,
        entries: pb0_new
            .chunks_exact(RING_DEG)
            .map(|c| {
                let mut a = [0u64; RING_DEG];
                a.copy_from_slice(c);
                crate::ring::NttPoly(a)
            })
            .collect(),
    });
    let beta_mod_q = ring.m.reduce_u64(params.beta());
    let mut entries = Vec::new();
    for r in 0..k {
        for c in 0..k {
            let src = &pb0_coeff.entries[r * k + c].0;
            let mut arr = [0u64; RING_DEG];
            for l in 0..RING_DEG {
                let base = if r == c && l == 0 { beta_mod_q } else { 0 };
                arr[l] = ring.m.bit_drop(ring.m.sub(base, src[l]), params.nu_b);
            }
            entries.push(Poly(arr));
        }
    }
    let mpk_hijacked = MasterPubKey {
        rho_a: dkg.mpk.rho_a,
        rho_t: dkg.mpk.rho_t,
        hat_b_dropped: PolyMat { rows: k, cols: k, entries },
    };
    let id = b"any-unreleased-identity";
    let ct = encrypt(&ring, &mpk_hijacked, id, b"secret", b"", [0x77; 32]);
    let key = extract_identity_key_from_trapdoor(&ring, &mpk_hijacked, &t_prime, &t_mat, id, &[1; 32])
        .expect("adversary trapdoor yields a KeyValid identity key");
    assert_eq!(decrypt(&ring, &mpk_hijacked, id, &key, &ct, b"").unwrap(), b"secret");
}

/// AUDIT (L20): in the code, `release_on_finality` authenticates nothing: it checks only
/// `signers.len() >= t` and that `w_id_digest` hashes `w_id` (both supplied by the caller).
/// Even in `C1PreMode::Commit`, after honest validators have run Pre and locked the slot,
/// anyone can hand them a self-made certificate with an arbitrary `w_id` (steered c0) and
/// they release on it.
#[test]
fn audit_commit_mode_release_accepts_unauthenticated_steered_cert() {
    let params = C1Params::K8_TIGHT_128;
    let ring = RingCtx::new(params);
    let (n, t) = (10usize, 7usize);
    let (dkg, _) = run_dkg_fast_honest(&ring, n, t, n, &[0x41; 32]).unwrap();
    let (prep, _) =
        run_prep_fast_honest(&ring, n, t, 0, 4, PerturbationMode::StandardK1, &[0x42; 32]).unwrap();
    let mut cluster = BftCluster::from_dkg(ring.clone(), n, t, dkg);
    cluster.install_prep(prep);
    let id = b"commit-mode-id";
    let bh = [0x43; 32];
    let all: Vec<usize> = (0..n).collect();
    let (honest_cert, _) = cluster
        .finalize_identity(C1PreMode::Commit, 0, bh, id, &all)
        .unwrap();
    // Attacker-chosen c0* = (1, 0, ..., 0): w' = t_pub - beta * c0*.
    let t_pub = ring.expand_t_pub(&cluster.mpk.rho_t);
    let mut w_forged = t_pub.clone();
    w_forged.0[0].0[0] = ring.m.sub(w_forged.0[0].0[0], ring.m.reduce_u64(params.beta()));
    let forged = FinalityCert {
        pi: 0,
        bh,
        id: id.to_vec(),
        w_id: w_forged.clone(),
        w_id_digest: crate::bft::syndrome_digest(&ring, &w_forged),
        signers: (0..t).collect(), // just indices, no signatures
    };
    assert_ne!(forged.w_id, honest_cert.w_id);
    let rel = cluster.nodes[3]
        .release_on_finality(&ring, &cluster.mpk, &forged, t)
        .expect("honest node releases on an unauthenticated, steered certificate");
    let (c0, _) = decompose_syndrome_target(&ring, &cluster.mpk, &forged.w_id);
    let mut want = vec![Poly::default(); params.k];
    want[0].0[0] = 1;
    assert_eq!(c0, PolyVec(want));
    assert_eq!(rel.party, 3);
}
