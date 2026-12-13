//! End-to-end tests and measurements for true known-key-unlinkable `D = 10` (`1,024`) and
//! `D = 20` (`1,048,576`) `sol_blake3` Merkle-pool `DRGDEL02` proofs in `panzk-passkey`.

use std::time::Instant;

use dsig_realcrypto::p256_ecdsa::{Modulus, N as P256_N, ProjectivePoint, U256, divrem_wide, inv_mod, verify_prehash};
use dsig_realcrypto::sha256::sha256;
use panzk_passkey::delegation::{
    ChannelDelegationScope, DEFAULT_POOL_DEPTH, DEFAULT_STATEMENT_BASE, FAST_POOL_DEPTH,
    POOL_DOM_CHANYM, POOL_DOM_NULLIF, POOL_DOM_PKHASH, POOL_DOM_PQBIND, PoolDelegationBundle,
    UnifiedDelegationBundle, delegation_challenge, derive_nullifier_key,
    derive_pool_nullifier_key, es256_cose_key, pool_chan_nym, pool_id_leaf, pool_merkle_root,
    pool_nullifier, pool_pk_hash, pool_pq_bind, redelegation_ticket_nonce, spend_ticket_nonce,
};
use panzk_passkey::statement::{Assertion, PoolStatement, PoolWitness, Statement, blake3_pair};
use panzk_passkey::zk_passkey::{PasskeyProfile, ZkPasskeySystem};
use panzk_xorand::blake3::{blake3_hash, blake3_keyed_hash};

struct TestKey {
    d: U256,
    qx: [u8; 32],
    qy: [u8; 32],
    cose_key: Vec<u8>,
}

impl TestKey {
    fn from_u256(d: U256) -> Self {
        let (qx_u, qy_u) = ProjectivePoint::GENERATOR.mul_scalar(&d).to_affine().expect("finite Q");
        let qx = qx_u.to_be_bytes();
        let qy = qy_u.to_be_bytes();
        let cose_key = es256_cose_key(&qx, &qy).to_vec();
        Self { d, qx, qy, cose_key }
    }

    fn sign_assertion(
        &self,
        rp_id: &str,
        origin: &str,
        challenge: &[u8; 32],
        sign_count: u32,
        extra_suffix: &str,
        nonce_k: U256,
    ) -> (Statement, Assertion) {
        let mut auth_data = Vec::with_capacity(37);
        auth_data.extend_from_slice(&sha256(rp_id.as_bytes()));
        auth_data.push(0x05); // UP | UV
        auth_data.extend_from_slice(&sign_count.to_be_bytes());

        let mut stmt = Statement {
            base: DEFAULT_STATEMENT_BASE,
            rp_id: rp_id.as_bytes().to_vec(),
            challenge: challenge.to_vec(),
            origin: origin.to_string(),
            stored_sign_count: sign_count.saturating_sub(1),
            require_uv: true,
            key_commitment: [0u8; 32],
            cdj_len: 0,
        };
        let mut cdj = stmt.prefix();
        cdj.extend_from_slice(extra_suffix.as_bytes());
        stmt.cdj_len = cdj.len();

        let (rx_u, _) = ProjectivePoint::GENERATOR.mul_scalar(&nonce_k).to_affine().expect("finite R");
        let (_, r_u) = divrem_wide(&rx_u.mul_wide(&U256::ONE), &P256_N);

        let cdj_hash = sha256(&cdj);
        let mut msg = auth_data.clone();
        msg.extend_from_slice(&cdj_hash);
        let e_bytes = sha256(&msg);
        let e_u = U256::from_be_bytes(&e_bytes);

        let (_, rd) = divrem_wide(&r_u.mul_wide(&self.d), &P256_N);
        let (sum, carry) = e_u.adc(&rd);
        let sum_mod = if carry || sum >= P256_N { sum.sbb(&P256_N).0 } else { sum };
        let k_inv = inv_mod(nonce_k, Modulus::N);
        let (_, s_u) = divrem_wide(&k_inv.mul_wide(&sum_mod), &P256_N);
        let (sig_r, sig_s) = (r_u.to_be_bytes(), s_u.to_be_bytes());

        let pk = dsig_realcrypto::p256_ecdsa::PublicKey::from_affine(
            U256::from_be_bytes(&self.qx),
            U256::from_be_bytes(&self.qy),
        )
        .expect("valid pk");
        assert!(verify_prehash(&pk, &e_bytes, &sig_r, &sig_s));

        (
            stmt,
            Assertion {
                auth_data,
                client_data_json: cdj,
                cose_key: self.cose_key.clone(),
                blind: [0u8; 32],
                sig_r,
                sig_s,
            },
        )
    }
}

fn synthetic_merkle_path(depth: usize, leaf_index: u32, seed: u8) -> (Vec<[u8; 32]>, Vec<bool>) {
    let mut sibs = Vec::with_capacity(depth);
    let mut dirs = Vec::with_capacity(depth);
    for lvl in 0..depth {
        let mut tag = [0u8; 34];
        tag[0] = seed;
        tag[1] = lvl as u8;
        tag[2..6].copy_from_slice(&leaf_index.to_le_bytes());
        sibs.push(blake3_hash(&tag));
        dirs.push(((leaf_index >> lvl) & 1) == 1);
    }
    (sibs, dirs)
}

#[test]
fn blake3_pair_matches_full_blake3_and_pool_circuit_satisfies_both_dirs() {
    for i in 0u8..16 {
        let a = [i.wrapping_mul(17); 32];
        let b = [i.wrapping_mul(31).wrapping_add(3); 32];
        let mut cat = [0u8; 64];
        cat[..32].copy_from_slice(&a);
        cat[32..].copy_from_slice(&b);
        assert_eq!(blake3_pair(&a, &b), blake3_hash(&cat));
    }

    let key = TestKey::from_u256(U256([0x1111, 0x2222, 0x3333, 0x4444]));
    let nk = derive_nullifier_key(&[0x5Au8; 32]);
    let scope = ChannelDelegationScope {
        channel_id: [0xC4; 32],
        spend_cap: 1_000_000,
        expiry_epoch: 10,
    };
    let ch = delegation_challenge(&[0xAB; 32], 1, &scope);
    let (stmt, assertion) = key.sign_assertion(
        "pool.example.test",
        "https://pool.example.test",
        &ch,
        5,
        "}",
        U256([0x9999, 0x8888, 0x7777, 0x6666]),
    );
    let pq_key_id = [0x4Au8; 32];
    let id_leaf = pool_id_leaf(&key.qx, &key.qy, &pq_key_id, &nk);
    let pool_id = [0x91u8; 32];
    let ticket_nonce = spend_ticket_nonce(&pool_id);

    // Check alternating left/right leaf index bits across D = 10 and D = 20.
    for (depth, leaf_idx) in [(FAST_POOL_DEPTH, 0b10_1010_0101u32), (DEFAULT_POOL_DEPTH, 0xA5A55u32)] {
        let (sibs, dirs) = synthetic_merkle_path(depth, leaf_idx, 0x33);
        let pool_root = pool_merkle_root(&id_leaf, &sibs, &dirs);
        let pool_stmt = PoolStatement {
            depth,
            pool_id,
            pool_root,
            channel_pda: scope.channel_id,
            ticket_nonce,
            chan_nym: pool_chan_nym(&nk, &scope.channel_id),
            nullifier: pool_nullifier(&nk, &ticket_nonce),
            pq_key_id,
        };
        let pw = PoolWitness { nk, merkle_sibs: sibs, merkle_dirs: dirs };
        let sys = ZkPasskeySystem::new_pool(&stmt, depth).expect("new_pool");
        let w = sys.binary_half().witness_pool(&stmt, &pool_stmt, &assertion, &pw).expect("witness_pool");
        assert!(sys.binary_half().holds_pool(&stmt, &pool_stmt, &w), "honest witness must hold at D={depth}");

        // Wrong nk -> fails.
        let mut bad_nk = pw.clone();
        bad_nk.nk[0] ^= 1;
        let w_bad_nk = sys.binary_half().witness_pool(&stmt, &pool_stmt, &assertion, &bad_nk).unwrap();
        assert!(!sys.binary_half().holds_pool(&stmt, &pool_stmt, &w_bad_nk));

        // Wrong sibling -> fails.
        let mut bad_sib = pw.clone();
        bad_sib.merkle_sibs[depth / 2][7] ^= 1;
        let w_bad_sib = sys.binary_half().witness_pool(&stmt, &pool_stmt, &assertion, &bad_sib).unwrap();
        assert!(!sys.binary_half().holds_pool(&stmt, &pool_stmt, &w_bad_sib));

        // Flipped direction bit -> fails.
        let mut bad_dir = pw.clone();
        bad_dir.merkle_dirs[0] = !bad_dir.merkle_dirs[0];
        let w_bad_dir = sys.binary_half().witness_pool(&stmt, &pool_stmt, &assertion, &bad_dir).unwrap();
        assert!(!sys.binary_half().holds_pool(&stmt, &pool_stmt, &w_bad_dir));
    }
}

#[test]
fn anon_pool_d10_and_d20_e2e_prove_verify_rejections_and_known_key_unlinkability() {
    let key = TestKey::from_u256(U256([
        0x1234_5678_9abc_def1,
        0x0fed_cba9_8765_4321,
        0x1111_2222_3333_4444,
        0x0000_0000_5555_6666,
    ]));
    let prf = [0x7Eu8; 32];
    let nk = derive_nullifier_key(&prf);
    let pq_key_id = [0x5Cu8; 32];
    let pk_hash = pool_pk_hash(&key.qx, &key.qy);
    let id_leaf = pool_id_leaf(&key.qx, &key.qy, &pq_key_id, &nk);

    let scope_1 = ChannelDelegationScope {
        channel_id: [0xA1u8; 32],
        spend_cap: 500_000,
        expiry_epoch: 20,
    };
    let pk_chan_1 = [0x11u8; 32];
    let ch_1 = delegation_challenge(&pk_chan_1, 1, &scope_1);
    let (stmt_1, assertion_1) = key.sign_assertion(
        "dregg.test",
        "https://dregg.test",
        &ch_1,
        7,
        "}",
        U256([0x7777_8888, 0x9999_aaaa, 0x1357_2468, 0x1234_5678]),
    );
    assert!(stmt_1.cdj_len <= 140, "compact Safari/iOS-style assertion len={}", stmt_1.cdj_len);

    // 1. Measure & verify D = 10 and D = 20 across Everyday80 and Standard128.
    let pool_id = [0x51u8; 32];
    for depth in [FAST_POOL_DEPTH, DEFAULT_POOL_DEPTH] {
        let (sibs, dirs) = synthetic_merkle_path(depth, 0x2ABu32 & ((1u32 << depth) - 1), 0x55);
        let pool_root = pool_merkle_root(&id_leaf, &sibs, &dirs);
        let ticket_nonce = spend_ticket_nonce(&pool_id);
        let pool_stmt = PoolStatement {
            depth,
            pool_id,
            pool_root,
            channel_pda: scope_1.channel_id,
            ticket_nonce,
            chan_nym: pool_chan_nym(&nk, &scope_1.channel_id),
            nullifier: pool_nullifier(&nk, &ticket_nonce),
            pq_key_id,
        };
        let pw = PoolWitness { nk, merkle_sibs: sibs, merkle_dirs: dirs };

        let t_build = Instant::now();
        let sys = ZkPasskeySystem::new_pool(&stmt_1, depth).expect("build pool system");
        let build_ms = t_build.elapsed().as_secs_f64() * 1e3;
        let (rows, wires, row_vars, seg_vars) = sys.spine_geometry();

        // Verify expected `run_hidden` + `Uniform` segment geometry (zero `b = 1` blinding half):
        // D=10 stays in 2^18 rows / 2^18 seg; D=20 fits in 2^19 rows / 2^19 seg.
        if depth == FAST_POOL_DEPTH {
            assert_eq!(row_vars, 18, "D=10 compact assertion must fit in row_vars=18");
            assert_eq!(seg_vars, 18, "D=10 compact assertion must fit in seg_vars=18");
        } else if depth == DEFAULT_POOL_DEPTH {
            assert_eq!(row_vars, 19, "D=20 compact assertion must fit in row_vars=19");
            assert_eq!(seg_vars, 19, "D=20 compact assertion must fit in seg_vars=19");
        }

        for profile in [PasskeyProfile::Everyday80, PasskeyProfile::Standard128] {
            let t0 = Instant::now();
            let proof = sys
                .prove_pool_spine_with_profile(&stmt_1, &pool_stmt, &assertion_1, &pw, profile, [0x41 + depth as u8; 32])
                .expect("prove pool");
            let prove_ms = t0.elapsed().as_secs_f64() * 1e3;

            let t1 = Instant::now();
            sys.verify_pool_spine_with_profile(&stmt_1, &pool_stmt, profile, &proof)
                .expect("verify pool");
            let verify_ms = t1.elapsed().as_secs_f64() * 1e3;

            let sz = proof.size_breakdown();
            eprintln!(
                "[anon-pool D={depth} cdj={}B profile={}] build={build_ms:.1}ms rows={rows} wires={wires} rv={row_vars} sv={seg_vars} prove={prove_ms:.1}ms verify={verify_ms:.1}ms bin={}B p256={}B mac={}B total={}B ({:.1} KiB)",
                stmt_1.cdj_len,
                profile.name(),
                sz.bin_bytes,
                sz.p256_bytes,
                sz.mac_bytes,
                sz.total_bytes,
                sz.total_bytes as f64 / 1024.0
            );

            // Verifier rejections on tampered public statement outputs/inputs:
            let mut bad_nym = pool_stmt;
            bad_nym.chan_nym[0] ^= 1;
            assert!(sys.verify_pool_spine_with_profile(&stmt_1, &bad_nym, profile, &proof).is_err());

            let mut bad_null = pool_stmt;
            bad_null.nullifier[31] ^= 1;
            assert!(sys.verify_pool_spine_with_profile(&stmt_1, &bad_null, profile, &proof).is_err());

            let mut bad_root = pool_stmt;
            bad_root.pool_root[15] ^= 1;
            assert!(sys.verify_pool_spine_with_profile(&stmt_1, &bad_root, profile, &proof).is_err());

            let mut bad_pda = pool_stmt;
            bad_pda.channel_pda[3] ^= 1;
            assert!(sys.verify_pool_spine_with_profile(&stmt_1, &bad_pda, profile, &proof).is_err());

            let mut bad_nonce = pool_stmt;
            bad_nonce.ticket_nonce[4] ^= 1;
            assert!(sys.verify_pool_spine_with_profile(&stmt_1, &bad_nonce, profile, &proof).is_err());

            let mut bad_pool_id = pool_stmt;
            bad_pool_id.pool_id[0] ^= 1;
            assert!(sys.verify_pool_spine_with_profile(&stmt_1, &bad_pool_id, profile, &proof).is_err());

            let mut bad_pq = pool_stmt;
            bad_pq.pq_key_id[0] ^= 1;
            assert!(sys.verify_pool_spine_with_profile(&stmt_1, &bad_pq, profile, &proof).is_err());

            // Profile downgrade rejected.
            let other = match profile {
                PasskeyProfile::Everyday80 => PasskeyProfile::Standard128,
                PasskeyProfile::Standard128 => PasskeyProfile::Everyday80,
            };
            assert!(sys.verify_pool_spine_with_profile(&stmt_1, &pool_stmt, other, &proof).is_err());
        }

        // Prover rejects wrong nk and wrong Merkle sibling cleanly.
        let mut wrong_nk_pw = pw.clone();
        wrong_nk_pw.nk[5] ^= 1;
        assert!(
            sys.prove_pool_spine_everyday80(&stmt_1, &pool_stmt, &assertion_1, &wrong_nk_pw, [0x99; 32]).is_err(),
            "wrong nk must be rejected"
        );
        let mut wrong_sib_pw = pw.clone();
        wrong_sib_pw.merkle_sibs[0][0] ^= 1;
        assert!(
            sys.prove_pool_spine_everyday80(&stmt_1, &pool_stmt, &assertion_1, &wrong_sib_pw, [0x99; 32]).is_err(),
            "wrong Merkle sibling must be rejected"
        );
    }

    // 2. Known-key unlinkability across two channels from the EXACT SAME `(qx, qy)` passkey at D = 20!
    let (sibs, dirs) = synthetic_merkle_path(DEFAULT_POOL_DEPTH, 123_456, 0x88);
    let pool_root = pool_merkle_root(&id_leaf, &sibs, &dirs);
    let pw = PoolWitness { nk, merkle_sibs: sibs, merkle_dirs: dirs };

    let ticket_1 = redelegation_ticket_nonce(&pool_id, &scope_1.channel_id, 1);
    let bundle_1 = PoolDelegationBundle::prove(
        PasskeyProfile::Everyday80,
        DEFAULT_STATEMENT_BASE,
        b"dregg.test".to_vec(),
        "https://dregg.test".into(),
        true,
        6,
        pk_chan_1,
        1,
        scope_1,
        pool_id,
        pool_root,
        ticket_1,
        pq_key_id,
        &assertion_1,
        &pw,
        [0x10; 32],
        None,
    )
    .expect("prove bundle 1");

    let scope_2 = ChannelDelegationScope {
        channel_id: [0xB2u8; 32],
        spend_cap: 750_000,
        expiry_epoch: 20,
    };
    let pk_chan_2 = [0x22u8; 32];
    let ch_2 = delegation_challenge(&pk_chan_2, 1, &scope_2);
    let (_, assertion_2) = key.sign_assertion(
        "dregg.test",
        "https://dregg.test",
        &ch_2,
        8,
        "}",
        U256([0x3333_4444, 0x5555_6666, 0x7777_8888, 0x9999_aaaa]),
    );
    let ticket_2 = redelegation_ticket_nonce(&pool_id, &scope_2.channel_id, 1);
    let bundle_2 = PoolDelegationBundle::prove(
        PasskeyProfile::Everyday80,
        DEFAULT_STATEMENT_BASE,
        b"dregg.test".to_vec(),
        "https://dregg.test".into(),
        true,
        7,
        pk_chan_2,
        1,
        scope_2,
        pool_id,
        pool_root,
        ticket_2,
        pq_key_id,
        &assertion_2,
        &pw,
        [0x20; 32],
        None,
    )
    .expect("prove bundle 2");

    let raw_1 = bundle_1.to_bytes();
    let raw_2 = bundle_2.to_bytes();
    let unified_1 = UnifiedDelegationBundle::from_bytes(&raw_1).unwrap();
    // UnifiedDelegationBundle::AnonPool fails closed when expected_pool is None!
    assert!(unified_1.verify(None).is_err());
    let UnifiedDelegationBundle::AnonPool(dec_1) = unified_1 else {
        panic!("expected AnonPool");
    };
    let UnifiedDelegationBundle::AnonPool(dec_2) = UnifiedDelegationBundle::from_bytes(&raw_2).unwrap() else {
        panic!("expected AnonPool");
    };
    dec_1.verify(DEFAULT_POOL_DEPTH, &pool_id).expect("verify bundle 1");
    dec_2.verify(DEFAULT_POOL_DEPTH, &pool_id).expect("verify bundle 2");
    // Wrong pinned depth or pool_id fails closed!
    assert!(dec_1.verify(DEFAULT_POOL_DEPTH - 1, &pool_id).is_err());
    assert!(dec_1.verify(DEFAULT_POOL_DEPTH, &[0x99; 32]).is_err());

    // Same public `(qx, qy)` passkey -> completely unlinkable `chan_nym`, `nullifier`, and proof commitments!
    assert_ne!(dec_1.pool.chan_nym, dec_2.pool.chan_nym);
    assert_ne!(dec_1.pool.nullifier, dec_2.pool.nullifier);
    assert_ne!(dec_1.proof.bin_opening.commitment_root(), dec_2.proof.bin_opening.commitment_root());
    assert_ne!(dec_1.proof.macs, dec_2.proof.macs);

    // An attacker holding `(qx, qy)` (hence `pk_hash`) cannot recompute `chan_nym` or `id_leaf`,
    // and zero secret bytes appear anywhere in the serialized wire bundle.
    assert_ne!(dec_1.pool.chan_nym, blake3_pair(&pk_hash, &scope_1.channel_id));
    assert_ne!(dec_2.pool.chan_nym, blake3_pair(&pk_hash, &scope_2.channel_id));
    for secret in [&key.qx[..], &key.qy[..], &prf[..], &nk[..], &pk_hash[..], &id_leaf[..]] {
        assert!(!raw_1.windows(secret.len()).any(|w| w == secret));
        assert!(!raw_2.windows(secret.len()).any(|w| w == secret));
    }

    // Re-delegating the SAME channel at epoch 2 preserves `chan_nym` for monotone revocation!
    let ch_1_ep2 = delegation_challenge(&[0x33u8; 32], 2, &scope_1);
    let (_, assertion_1_ep2) = key.sign_assertion(
        "dregg.test",
        "https://dregg.test",
        &ch_1_ep2,
        9,
        "}",
        U256([0xaaaa_1111, 0xbbbb_2222, 0xcccc_3333, 0xdddd_4444]),
    );
    let ticket_1_ep2 = redelegation_ticket_nonce(&pool_id, &scope_1.channel_id, 2);
    let bundle_1_ep2 = PoolDelegationBundle::prove(
        PasskeyProfile::Everyday80,
        DEFAULT_STATEMENT_BASE,
        b"dregg.test".to_vec(),
        "https://dregg.test".into(),
        true,
        8,
        [0x33u8; 32],
        2,
        scope_1,
        pool_id,
        pool_root,
        ticket_1_ep2,
        pq_key_id,
        &assertion_1_ep2,
        &pw,
        [0x30; 32],
        None,
    )
    .expect("prove epoch 2 re-delegation");
    assert_eq!(bundle_1_ep2.pool.chan_nym, bundle_1.pool.chan_nym);
    assert_ne!(bundle_1_ep2.pool.nullifier, bundle_1.pool.nullifier);
    bundle_1_ep2.verify(DEFAULT_POOL_DEPTH, &pool_id).expect("verify epoch 2");

    // 3. Also measure a Chrome desktop assertion (~241 B, matching Chrome's real `other_keys_can_be_added_here` field) at D = 20 Everyday80!
    let chrome_extra = r#","other_keys_can_be_added_here":"do not compare clientDataJSON against a template. See https://goo.gl/yabPex"}"#;
    let (stmt_chrome, a_chrome) = key.sign_assertion(
        "dregg.test",
        "https://dregg.test",
        &ch_1,
        10,
        chrome_extra,
        U256([0x5555_1234, 0x6666_5678, 0x7777_9abc, 0x8888_def0]),
    );
    let sys_chrome = ZkPasskeySystem::new_pool(&stmt_chrome, DEFAULT_POOL_DEPTH).expect("chrome D=20");
    let (cr, cw, crv, csv) = sys_chrome.spine_geometry();
    let pool_stmt_c = PoolStatement {
        depth: DEFAULT_POOL_DEPTH,
        pool_id,
        pool_root,
        channel_pda: scope_1.channel_id,
        ticket_nonce: ticket_1,
        chan_nym: pool_chan_nym(&nk, &scope_1.channel_id),
        nullifier: pool_nullifier(&nk, &ticket_1),
        pq_key_id,
    };
    let t0 = Instant::now();
    let p_chrome = sys_chrome
        .prove_pool_spine_everyday80(&stmt_chrome, &pool_stmt_c, &a_chrome, &pw, [0x77; 32])
        .expect("prove chrome D=20");
    let prove_ms = t0.elapsed().as_secs_f64() * 1e3;
    let t1 = Instant::now();
    sys_chrome.verify_pool_spine_everyday80(&stmt_chrome, &pool_stmt_c, &p_chrome).expect("verify chrome D=20");
    let verify_ms = t1.elapsed().as_secs_f64() * 1e3;
    let sz_c = p_chrome.size_breakdown();
    eprintln!(
        "[anon-pool D=20 chrome cdj={}B profile=everyday-80] rows={cr} wires={cw} rv={crv} sv={csv} prove={prove_ms:.1}ms verify={verify_ms:.1}ms bin={}B p256={}B mac={}B total={}B ({:.1} KiB)",
        stmt_chrome.cdj_len,
        sz_c.bin_bytes,
        sz_c.p256_bytes,
        sz_c.mac_bytes,
        sz_c.total_bytes,
        sz_c.total_bytes as f64 / 1024.0
    );
    assert_eq!(crv, 19);
    assert_eq!(csv, 19);
}

#[test]
fn keyed_blake3_domain_separation_blocks_oracle_and_d_minus_1_forgery_and_mode_confusion() {
    let key = TestKey::from_u256(U256([0xA1A2, 0xB1B2, 0xC1C2, 0xD1D2]));
    let prf = [0x44u8; 32];
    let pool_a = [0x11u8; 32];
    let pool_b = [0x22u8; 32];
    let nk_a = derive_pool_nullifier_key(&prf, &pool_a);
    let nk_b = derive_pool_nullifier_key(&prf, &pool_b);
    let pq_a = [0x6Au8; 32];
    let pq_b = [0x6Bu8; 32];
    assert_ne!(nk_a, nk_b);
    assert_ne!(pool_id_leaf(&key.qx, &key.qy, &pq_a, &nk_a), pool_id_leaf(&key.qx, &key.qy, &pq_a, &nk_b));
    assert_ne!(pool_id_leaf(&key.qx, &key.qy, &pq_a, &nk_a), pool_id_leaf(&key.qx, &key.qy, &pq_b, &nk_a));
    assert_ne!(spend_ticket_nonce(&pool_a), spend_ticket_nonce(&pool_b));

    // 1. Verify exact bit-parity with official BLAKE3 KEYED_HASH (flags=0x1b) across all 5 domain keys
    //    and pairwise disjointness with unkeyed sol_blake3 Merkle compression (flags=0x0b).
    let mut cat_xy = [0u8; 64];
    cat_xy[..32].copy_from_slice(&key.qx);
    cat_xy[32..].copy_from_slice(&key.qy);
    assert_eq!(
        pool_pk_hash(&key.qx, &key.qy),
        blake3_keyed_hash(&blake3_hash(POOL_DOM_PKHASH), &cat_xy)
    );
    assert_ne!(pool_pk_hash(&key.qx, &key.qy), blake3_pair(&key.qx, &key.qy));

    let pk_h = pool_pk_hash(&key.qx, &key.qy);
    let leaf_key = pool_pq_bind(&pq_a);
    let mut pre_pq = Vec::from(POOL_DOM_PQBIND);
    pre_pq.extend_from_slice(&pq_a);
    assert_eq!(leaf_key, blake3_hash(&pre_pq));

    let mut cat_leaf = [0u8; 64];
    cat_leaf[..32].copy_from_slice(&pk_h);
    cat_leaf[32..].copy_from_slice(&nk_a);
    assert_eq!(
        pool_id_leaf(&key.qx, &key.qy, &pq_a, &nk_a),
        blake3_keyed_hash(&leaf_key, &cat_leaf)
    );
    assert_ne!(pool_id_leaf(&key.qx, &key.qy, &pq_a, &nk_a), blake3_pair(&pk_h, &nk_a));

    let channel_pda_a = [0xAAu8; 32];
    let mut cat_nym = [0u8; 64];
    cat_nym[..32].copy_from_slice(&nk_a);
    cat_nym[32..].copy_from_slice(&channel_pda_a);
    let chan_nym_a = pool_chan_nym(&nk_a, &channel_pda_a);
    assert_eq!(chan_nym_a, blake3_keyed_hash(&blake3_hash(POOL_DOM_CHANYM), &cat_nym));
    assert_ne!(chan_nym_a, blake3_pair(&nk_a, &channel_pda_a));

    // (a) Cross-channel deanonymization oracle regression:
    //     Even if a hostile verifier sets `ticket_nonce = channel_pda_A`, `nullifier_B != chan_nym_A`!
    let oracle_nullifier = pool_nullifier(&nk_a, &channel_pda_a);
    assert_eq!(oracle_nullifier, blake3_keyed_hash(&blake3_hash(POOL_DOM_NULLIF), &cat_nym));
    assert_ne!(
        oracle_nullifier, chan_nym_a,
        "ticket_nonce = channel_pda_A must NEVER collide with chan_nym_A"
    );
    assert_ne!(spend_ticket_nonce(&pool_a), redelegation_ticket_nonce(&pool_a, &channel_pda_a, 1));

    // (b) `D - 1` internal-node-as-leaf 2-for-1 forgery attack MUST fail BOTH in-circuit AND at verify!
    //     Attacker deposits `L_0 = pk_hash_A` at even index 0; honest user deposits `L_1` at index 1.
    //     Level-1 Merkle node is `M_{1,0} = blake3_pair(pk_hash_A, L_1)` (unkeyed flags=0x0b).
    let depth = 4usize;
    let l1_honest = blake3_hash(b"honest-user-leaf-1");
    let m10 = blake3_pair(&pk_h, &l1_honest);
    let (upper_sibs, upper_dirs) = synthetic_merkle_path(depth - 1, 0, 0x77);
    let real_root = pool_merkle_root(&m10, &upper_sibs, &upper_dirs);

    // Domain separation guarantees `id_leaf(qx, qy, pq_a, nk' = L_1)` != `M_{1,0}`!
    let forged_id_leaf = pool_id_leaf(&key.qx, &key.qy, &pq_a, &l1_honest);
    assert_ne!(forged_id_leaf, m10, "keyed id_leaf must never equal unkeyed Merkle internal node");
    assert_ne!(pool_merkle_root(&forged_id_leaf, &upper_sibs, &upper_dirs), real_root);

    let scope = ChannelDelegationScope {
        channel_id: [0xEEu8; 32],
        spend_cap: 100_000,
        expiry_epoch: 10,
    };
    let ch = delegation_challenge(&[0x55; 32], 1, &scope);
    let (stmt, assertion) = key.sign_assertion(
        "dregg.test",
        "https://dregg.test",
        &ch,
        2,
        "}",
        U256([0x1234, 0x5678, 0x9abc, 0xdef0]),
    );
    let spend_nonce = spend_ticket_nonce(&pool_a);
    let forged_stmt = PoolStatement {
        depth: depth - 1,
        pool_id: pool_a,
        pool_root: real_root,
        channel_pda: scope.channel_id,
        ticket_nonce: spend_nonce,
        chan_nym: pool_chan_nym(&l1_honest, &scope.channel_id),
        nullifier: pool_nullifier(&l1_honest, &spend_nonce),
        pq_key_id: pq_a,
    };
    let forged_pw = PoolWitness {
        nk: l1_honest,
        merkle_sibs: upper_sibs.clone(),
        merkle_dirs: upper_dirs.clone(),
    };
    let sys_d_minus_1 = ZkPasskeySystem::new_pool(&stmt, depth - 1).expect("new_pool D-1");
    let w_forged = sys_d_minus_1
        .binary_half()
        .witness_pool(&stmt, &forged_stmt, &assertion, &forged_pw)
        .expect("witness_pool");
    assert!(
        !sys_d_minus_1.binary_half().holds_pool(&stmt, &forged_stmt, &w_forged),
        "D-1 internal-node-as-leaf forgery MUST fail in-circuit"
    );
    assert!(
        sys_d_minus_1
            .prove_pool_spine_everyday80(&stmt, &forged_stmt, &assertion, &forged_pw, [0x11; 32])
            .is_err(),
        "proving D-1 internal-node-as-leaf forgery MUST be rejected"
    );

    // Even if a prover builds a valid D-1 bundle for its own root, `verify(D, pool_id)` rejects it!
    let forged_root_d_minus_1 = pool_merkle_root(&forged_id_leaf, &upper_sibs, &upper_dirs);
    let d_minus_1_bundle = PoolDelegationBundle::prove(
        PasskeyProfile::Everyday80,
        DEFAULT_STATEMENT_BASE,
        b"dregg.test".to_vec(),
        "https://dregg.test".into(),
        true,
        1,
        [0x55; 32],
        1,
        scope,
        pool_a,
        forged_root_d_minus_1,
        spend_nonce,
        pq_a,
        &assertion,
        &forged_pw,
        [0x19; 32],
        None,
    )
    .expect("valid D-1 bundle");
    assert!(
        d_minus_1_bundle.verify(depth, &pool_a).is_err(),
        "verify MUST reject depth D-1 bundle when expected_depth is D"
    );

    // (c) Pinned-key entry points on a pool system return `Err`, never panic (A-P2-2).
    assert!(sys_d_minus_1.binary_half().try_instance(&stmt).is_err());
    assert!(
        sys_d_minus_1.prove_spine(&stmt, &assertion, [0x22; 32]).is_err(),
        "ZkPasskeySystem::prove_spine on a pool system must return Err instead of panicking"
    );
}
