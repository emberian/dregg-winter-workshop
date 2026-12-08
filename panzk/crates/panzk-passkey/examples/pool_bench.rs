//! Anonymous Merkle-pool (`DRGDEL02`) system build, prove and verify timings at `D = 10` and
//! `D = 20`, with a digest of each proof (proofs are a function of the prover seed).
//!
//! ```text
//! cargo run --release -p panzk-passkey --example pool_bench -- [DEPTH..]
//! POOL_BENCH_REPS=3  POOL_BENCH_BUILD_ONLY=1
//! ```
//!
//! `verify_ms` reuses the prover's system; `fresh_verify_ms` verifies on a newly built system, as
//! a verifier does for each statement (`build_ms` excluded).

use std::time::Instant;

use dsig_realcrypto::p256_ecdsa::{Modulus, N as P256_N, ProjectivePoint, U256, divrem_wide, inv_mod, verify_prehash};
use dsig_realcrypto::sha256::sha256;
use panzk_passkey::delegation::{
    ChannelDelegationScope, DEFAULT_POOL_DEPTH, DEFAULT_STATEMENT_BASE, FAST_POOL_DEPTH, delegation_challenge,
    derive_nullifier_key, es256_cose_key, pool_chan_nym, pool_id_leaf, pool_merkle_root, pool_nullifier,
    spend_ticket_nonce,
};
use panzk_passkey::statement::{Assertion, PoolStatement, PoolWitness, Statement};
use panzk_passkey::zk_passkey::{PasskeyProfile, ZkPasskeySystem};
use panzk_xorand::blake3::blake3_hash;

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


fn ms(t: Instant) -> f64 {
    t.elapsed().as_secs_f64() * 1e3
}

fn main() {
    let key = TestKey::from_u256(U256([
        0x1234_5678_9abc_def1,
        0x0fed_cba9_8765_4321,
        0x1111_2222_3333_4444,
        0x0000_0000_5555_6666,
    ]));
    let nk = derive_nullifier_key(&[0x7Eu8; 32]);
    let pq_key_id = [0x5Cu8; 32];
    let id_leaf = pool_id_leaf(&key.qx, &key.qy, &pq_key_id, &nk);
    let scope = ChannelDelegationScope { channel_id: [0xA1u8; 32], spend_cap: 500_000, expiry_epoch: 20 };
    let challenge = delegation_challenge(&[0x11u8; 32], 1, &scope);
    let (stmt, assertion) = key.sign_assertion(
        "dregg.test",
        "https://dregg.test",
        &challenge,
        7,
        "}",
        U256([0x7777_8888, 0x9999_aaaa, 0x1357_2468, 0x1234_5678]),
    );
    let depths: Vec<usize> = std::env::args().skip(1).filter_map(|a| a.parse().ok()).collect();
    let depths = if depths.is_empty() { vec![FAST_POOL_DEPTH, DEFAULT_POOL_DEPTH] } else { depths };
    let reps: usize = std::env::var("POOL_BENCH_REPS").ok().and_then(|s| s.parse().ok()).unwrap_or(1);
    let build_only = std::env::var_os("POOL_BENCH_BUILD_ONLY").is_some();
    let pool_id = [0x51u8; 32];
    for depth in depths {
        let (sibs, dirs) = synthetic_merkle_path(depth, 0x2ABu32 & ((1u32 << depth) - 1), 0x55);
        let ticket_nonce = spend_ticket_nonce(&pool_id);
        let pool_stmt = PoolStatement {
            depth,
            pool_id,
            pool_root: pool_merkle_root(&id_leaf, &sibs, &dirs),
            channel_pda: scope.channel_id,
            ticket_nonce,
            chan_nym: pool_chan_nym(&nk, &scope.channel_id),
            nullifier: pool_nullifier(&nk, &ticket_nonce),
            pq_key_id,
        };
        let pw = PoolWitness { nk, merkle_sibs: sibs, merkle_dirs: dirs };
        for rep in 0..reps {
            let t = Instant::now();
            let sys = ZkPasskeySystem::new_pool(&stmt, depth).expect("build");
            let build_ms = ms(t);
            let (rows, wires, rv, sv) = sys.spine_geometry();
            if build_only {
                println!("D={depth} rep={rep} build_ms={build_ms:.1} rows={rows} wires={wires} rv={rv} sv={sv}");
                continue;
            }
            for profile in [PasskeyProfile::Everyday80, PasskeyProfile::Standard128] {
                let t = Instant::now();
                let proof = sys
                    .prove_pool_spine_with_profile(&stmt, &pool_stmt, &assertion, &pw, profile, [0x41 + depth as u8; 32])
                    .expect("prove");
                let prove_ms = ms(t);
                let t = Instant::now();
                sys.verify_pool_spine_with_profile(&stmt, &pool_stmt, profile, &proof).expect("verify");
                let verify_ms = ms(t);
                let fresh = ZkPasskeySystem::new_pool(&stmt, depth).expect("build");
                let t = Instant::now();
                fresh.verify_pool_spine_with_profile(&stmt, &pool_stmt, profile, &proof).expect("fresh verify");
                let fresh_verify_ms = ms(t);
                let bytes = proof.to_bytes();
                let digest: String = blake3_hash(&bytes)[..8].iter().map(|b| format!("{b:02x}")).collect();
                println!(
                    "D={depth} rep={rep} profile={} build_ms={build_ms:.1} rows={rows} wires={wires} rv={rv} sv={sv} prove_ms={prove_ms:.1} verify_ms={verify_ms:.1} fresh_verify_ms={fresh_verify_ms:.1} proof_bytes={} digest={digest}",
                    profile.name(),
                    bytes.len(),
                );
            }
        }
    }
}
