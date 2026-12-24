// SPDX-License-Identifier: AGPL-3.0-or-later
//! Emit a real `K = 5120` Bonsai-27B `BonsaiAuditReceipt` (`DPWT`, `689 B` / `1,298 B`
//! `ErasureReceipt`, and `PTJ1` / `PTC1` `1,160 B` `SingleColumnPtq1Proof`) and optionally
//! dump the binary artifacts to an output directory for cross-verification with
//! `dreggference-wire` and `dreggference-col-dispute`.

use std::path::PathBuf;
use std::time::Instant;

use dark_pcg_custody::entropy::OsEntropy;
use dark_pcg_custody::erasure_attestation::{ErasureScope, IngestPayload, PlasticCustodian, PlasticOwner, DK};
use dark_pouw::bonsai_ternary_pouw::{
    lift_quotient, primes5, settle_q5_lift, Crt5, IntWeight, H5, PRIMES5, Q5,
};
use dark_pouw::pouw::{DigestMode, Dims, Header, Job, TranscriptMode};
use dark_pouw::pouw_receipt::{
    bonsai_audit_settle_context, settled_statement_digest, AuditVerifyExpectation, BonsaiAuditReceipt,
    COL_DISPUTE_JOB_SIZE,
};
use dark_pouw::proof_freivalds::prove_winning_tile;
use dark_pouw::vulkan_miner::{mine_plane_ptq1_cpu, prepare_plane, Ptq1Weight, TILE};
use dark_pouw::weight_binding::Ptq1WeightTree;

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

fn main() {
    let out_dir = std::env::args().nth(1).map(PathBuf::from);
    let (m, k, n, r) = (16usize, 5120usize, 256usize, TILE);
    let dims = Dims { m, k, n, r };
    let primes = primes5();

    let mut st = 0x51a7_9b3c_d00d_42f1u64;
    let mut next = || {
        st = st.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        st
    };

    let groups = k / TILE;
    let mut codes_nk = vec![0i8; n * k];
    let mut scales = vec![0f32; n * groups];
    for col in 0..n {
        for bl in 0..groups {
            scales[col * groups + bl] = 0.7 + ((next() >> 33) % 60) as f32 * 0.01;
            for e in 0..TILE {
                codes_nk[col * k + bl * TILE + e] = ((next() >> 33) % 3) as i8 - 1;
            }
        }
    }
    let iw = IntWeight::from_ternary("bonsai_k5120_receipt", &codes_nk, &scales, n, k, 12);
    let ptq = Ptq1Weight::from_int_weight(&iw.w, k, n).expect("valid PTQ1_0");
    let ptree = Ptq1WeightTree::commit(&ptq);

    let t_tok = 4usize;
    let bc: Vec<i64> = (0..t_tok * k)
        .map(|_| {
            let raw = (next() % Q5) as i64;
            if raw > H5 as i64 { raw - Q5 as i64 } else { raw }
        })
        .collect();
    let a_planes: Vec<Vec<u8>> = primes
        .iter()
        .map(|f| {
            let mut plane = vec![0u8; m * k];
            for idx in 0..t_tok * k {
                plane[idx] = f.from_i64(bc[idx]) as u8;
            }
            plane
        })
        .collect();
    let b_planes: Vec<Vec<u8>> = primes.iter().map(|f| ptq.residue_plane(f)).collect();

    let job = Job::commit(dims, primes.clone(), a_planes.clone(), b_planes);
    let header = Header { sigma: [0x3Cu8; 32], eta: 7, root: job.root() };
    let ops = prepare_plane(&a_planes[0], &header, 0, &dims, &primes[0]);
    let (_, stats) = mine_plane_ptq1_cpu(
        &ops,
        &ptq,
        &dims,
        TranscriptMode::ProductTile,
        DigestMode::TurboShake256,
        u64::MAX,
        true,
    );
    let (bi, bl, bj, su, sv) = stats.best_at;
    let winning_tile = prove_winning_tile(
        &job,
        &header,
        0,
        bi as usize,
        bl as usize,
        bj as usize,
        su as usize,
        sv as usize,
    );

    let mut y_planes: Vec<Vec<u32>> = Vec::with_capacity(5);
    for (t, f) in primes.iter().enumerate() {
        let mut y_t = vec![0u32; t_tok * n];
        for row in 0..t_tok {
            for col in 0..n {
                let mut acc = 0u64;
                for kk in 0..k {
                    acc += a_planes[t][row * k + kk] as u64 * job.b[t][kk * n + col] as u64;
                }
                y_t[row * n + col] = (acc % f.p as u64) as u32;
            }
        }
        y_planes.push(y_t);
    }
    let crt = Crt5::new();
    let y5: Vec<i64> = (0..t_tok * n)
        .map(|idx| {
            let res: [u32; 5] = std::array::from_fn(|t| y_planes[t][idx]);
            crt.reconstruct_centered(&res)
        })
        .collect();
    let z_wrap = lift_quotient(&bc, t_tok, &iw, &y5);
    // Solana account address of the standalone parity fixture claimant (derived from seed [0xA5; 32]).
    let claimant = [41, 229, 131, 58, 145, 90, 100, 41, 164, 227, 167, 148, 132, 117, 195, 56,
                    239, 67, 110, 184, 43, 232, 156, 146, 240, 89, 112, 68, 3, 219, 157, 85];
    let source_job = [0x6Bu8; 32]; // Standalone fixture address.
    let (prompt_commitment, response_commitment, mac2_root) = ([0x12u8; 32], [0x34u8; 32], [0x56u8; 32]);
    // The audited matmul is settled under the audit context: tile job root + dispute job + prompt.
    let settle_ctx = bonsai_audit_settle_context(&header.root, &claimant, &source_job, &prompt_commitment);
    let settled = settle_q5_lift(&bc, &iw, &y5, &z_wrap, t_tok, &settle_ctx).expect("Q5 lift settles");

    let mut rng = OsEntropy::open().unwrap();
    let mut tag = [0u8; 8];
    rng.fill(&mut tag);
    let dir = std::env::temp_dir().join(format!("pouw-export-{}-{}", std::process::id(), hex(&tag)));
    std::fs::create_dir(&dir).unwrap();
    let threads: Vec<_> = (0..3)
        .map(|id| {
            let d = dir.clone();
            std::thread::spawn(move || PlasticCustodian::start(id, &d)?.serve())
        })
        .collect();
    let mut owner = PlasticOwner::connect(&dir).unwrap();
    owner.setup(1).unwrap();
    let x1: Vec<i64> = (0..DK).map(|i| ((i * 7 + 3) % 41) as i64 - 20).collect();
    let t1: Vec<i64> = (0..DK).map(|i| ((i * 11 + 5) % 41) as i64 - 20).collect();
    owner.ingest(1, 1, &IngestPayload::honest(&x1, &t1)).unwrap().verdict.unwrap();
    let prev_commits = owner.realm_state_commits(1).unwrap();
    let custodians = owner.custodian_pks();
    // dreggference settles `realm == target == job_id`; realm 1, episode 1 is job 1.
    let erasure_scope = ErasureScope { program: [0x43; 32], job_id: 1 };
    let erasure_receipt = owner.revoke_episode(1, 1, &erasure_scope).unwrap().receipt;
    owner.shutdown().unwrap();
    for th in threads {
        th.join().unwrap().unwrap();
    }
    for i in 0..3 {
        let _ = std::fs::remove_file(dir.join(format!("pm-peer{i}.sock")));
        let _ = std::fs::remove_file(dir.join(format!("pm-owner{i}.sock")));
    }
    let _ = std::fs::remove_dir(&dir);

    let dispute_row_t = 1u32;
    let dispute_col_j = 137usize;
    let bc_row = bc[dispute_row_t as usize * k..(dispute_row_t as usize + 1) * k].to_vec();

    let t0 = Instant::now();
    let receipt = BonsaiAuditReceipt::build(
        &ptree,
        &header,
        &dims,
        PRIMES5.len() as u8,
        DigestMode::TurboShake256,
        u64::MAX,
        &winning_tile,
        &settled,
        claimant,
        source_job,
        prompt_commitment,
        response_commitment,
        mac2_root,
        &erasure_receipt,
        &erasure_scope,
        &bc,
        dispute_col_j,
        dispute_row_t,
    )
    .expect("build BonsaiAuditReceipt");
    let build_ms = t0.elapsed().as_secs_f64() * 1e3;

    let tv = Instant::now();
    let exp = AuditVerifyExpectation {
        model_ptq1_root: ptree.record.root,
        prompt_commitment,
        response_commitment,
        mac2_root,
        settled_digest: settled_statement_digest(settled.statement()),
        claimant,
        source_job,
        expected_tile_sigma: header.sigma,
        expected_tile_eta: header.eta,
        expected_pow_target: u64::MAX,
        expected_row_t: dispute_row_t,
        expected_col_j: dispute_col_j as u32,
        expected_custodians: custodians.to_vec(),
        expected_prev_commits: prev_commits.to_vec(),
        erasure_scope,
    };
    receipt
        .verify(&exp, &bc_row)
        .expect("verify BonsaiAuditReceipt");
    let verify_ms = tv.elapsed().as_secs_f64() * 1e3;

    let scp = &receipt.single_column_proof;
    println!("BonsaiAuditReceipt (K={k}, N={n}, M={m}) verified OK:");
    println!("  model_ptq1_root         = {}", hex(&receipt.statement.model_ptq1_root));
    println!("  statement_digest        = {}", hex(&receipt.statement.transcript_digest()));
    println!("  dpwt_bundle_bytes       = {} B", receipt.tile_dispute_bundle_bytes.len());
    println!("  erasure_core_bytes      = {} B", receipt.erasure_core_bytes.len());
    println!("  erasure_attested_bytes  = {} B", receipt.erasure_attested_bytes.len());
    println!(
        "  ptj1_job_account_bytes  = {} B (ix0={} B, ix1={} B)",
        COL_DISPUTE_JOB_SIZE,
        scp.to_col_dispute_job_ix0_args(&claimant, &source_job).unwrap().len(),
        scp.to_col_dispute_claim_ix1_instruction().unwrap().len() - 1
    );
    println!(
        "  single_col_k5120_bytes  = {} B ({:.2} KiB)",
        scp.column_data_bytes().len(),
        scp.column_data_bytes().len() as f64 / 1024.0
    );
    println!(
        "  col_dispute_cache_bytes = {} B",
        scp.to_col_dispute_cache_bytes().unwrap().len()
    );
    println!("  build_ms = {build_ms:.1} ms, verify_ms = {verify_ms:.1} ms");

    if let Some(dir) = out_dir {
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("model_ptq1_root.bin"), receipt.statement.model_ptq1_root).unwrap();
        std::fs::write(dir.join("dpwt_bundle.bin"), &receipt.tile_dispute_bundle_bytes).unwrap();
        std::fs::write(dir.join(format!("erasure_core_{}.bin", receipt.erasure_core_bytes.len())), &receipt.erasure_core_bytes).unwrap();
        std::fs::write(dir.join(format!("erasure_attested_{}.bin", receipt.erasure_attested_bytes.len())), &receipt.erasure_attested_bytes).unwrap();
        std::fs::write(dir.join("ptj1_ix0.bin"), receipt.col_dispute_job_ix0_instruction().unwrap()).unwrap();
        std::fs::write(dir.join("ptj1_ix1.bin"), scp.to_col_dispute_claim_ix1_instruction().unwrap()).unwrap();
        std::fs::write(dir.join("ptc1_ix2.bin"), scp.to_col_dispute_cache_ix2_instruction().unwrap()).unwrap();
        std::fs::write(dir.join("ptc1_cache_1205.bin"), scp.to_col_dispute_cache_bytes().unwrap()).unwrap();
        std::fs::write(dir.join("ptc1_tiles.bin"), scp.all_tile_witness_bytes().unwrap()).unwrap();
        std::fs::write(dir.join("ptj1_resolve_witness.bin"), scp.to_col_dispute_resolve_witness(&bc_row).unwrap()).unwrap();
        std::fs::write(dir.join("ptj1_job_198.bin"), receipt.col_dispute_job_account_bytes(Some(scp.claimed_dot_mod_q5)).unwrap()).unwrap();
        println!("Wrote binary cross-check artifacts to {}", dir.display());
    }
}
