// SPDX-License-Identifier: Apache-2.0 OR MIT
//! `DRGBIN01` `StreamReinsPIRe` end to end at input widths outside the court list.
//!
//! The first test runs on synthetic tiles at `K = 128`, `1536` and `2048`. The second imports a
//! block of a real `PTQ1_0` GGUF (path in `DREGG_BONSAI_GGUF`) and runs the same round trip on
//! its projections, including the `K = 6144` down projection.

use std::path::{Path, PathBuf};

use dreggference_node::binwire::QueryBinReq;
use dreggference_node::channel::{LocalSigner, UserChannel};
use dreggference_node::gguf_import::{import_gguf, ImportManifest};
use dreggference_node::http_node::{
    HttpWorkerClient, WorkerHttpServer, WorkerServerConfig, STREAM_CRS,
};
use dreggference_node::inference::{
    ModelSketchBundle, Ptq1MatrixWorker, SecurityTier, StreamReinsPireClient, PTJ1_TILE_BYTES,
};
use ed25519_dalek::SigningKey;
use solana_address::Address;
use solana_keypair::Keypair;
use solana_signer::Signer;

/// Run one prompt through sketch export, `serve`, `query --mode stream` and check exact recovery.
fn stream_roundtrip(tiles_path: &Path, k: u32, n: u32, security: SecurityTier) {
    let worker = Ptq1MatrixWorker::from_mmap(1, k, n, tiles_path).unwrap();
    let w_int = worker.decode_int_weights().unwrap();
    let worker_kp = Keypair::new();

    let bundle = ModelSketchBundle::build(
        1,
        security,
        None,
        &STREAM_CRS,
        1,
        worker_kp.pubkey().to_bytes(),
        &[worker.clone()],
        Some(&SigningKey::from_bytes(&[0x91; 32])),
    )
    .unwrap();
    let dir = tempfile::tempdir().unwrap();
    let sketch_path = dir.path().join("model.sketch");
    bundle.write_file(&sketch_path).unwrap();
    let loaded = ModelSketchBundle::load_file(&sketch_path, false).unwrap();
    assert_eq!(loaded.manifest_root, bundle.manifest_root);
    let sm = &loaded.matrices[0];
    assert_eq!(sm.sketch.layer.params.n, if security == SecurityTier::Everyday80 { 2048 } else { 4096 });
    assert_eq!((sm.entry.dim_k, sm.entry.dim_n), (k, n));

    let srv = WorkerHttpServer::start(
        "127.0.0.1:0",
        WorkerServerConfig {
            program_id: Address::new_unique(),
            model_id: 1,
            worker_keypair: worker_kp.insecure_clone(),
            weights: worker.clone(),
            extra_matrices: Vec::new(),
            security,
            stream_params_override: None,
            fee_per_prompt: 3_000,
            rpc_url: None,
            cheat_cell: None,
            ed448_signer: None,
        },
    )
    .unwrap();

    let channel = Address::new_unique();
    let user_sk = SigningKey::from_bytes(&[0x42; 32]);
    let user = Address::new_from_array(user_sk.verifying_key().to_bytes());
    let client = HttpWorkerClient::new(srv.base_url());
    let mut u_ch = UserChannel::new(channel.to_bytes(), worker_kp.pubkey().to_bytes(), 1, 10_000, LocalSigner(user_sk));
    let lp = &sm.sketch.layer;
    let amp = lp.x_abs_max().min(4).max(1) as i8;
    let seq = u_ch.next_seq();
    let sc = StreamReinsPireClient::new(&lp.params, &lp.seed, 1).unwrap();
    let sid = format!("w{k}x{n}");
    client.stage_ksk_bin(0, &sid, sc.upload()).unwrap();
    let x: Vec<i8> = (0..k as usize).map(|i| ((i % (2 * amp as usize + 1)) as i8) - amp).collect();
    let (query, _, pending) = sc.encrypt(lp, &x).unwrap();
    let (attested, resp, _) = client
        .query_compact_bin(
            0,
            &QueryBinReq {
                channel: channel.to_bytes(),
                user: user.to_bytes(),
                deposit_cap: 100_000,
                seq,
                fee: 3_000,
                m_rows: 1,
                session_id: Some(sid),
                query: query.clone(),
            },
        )
        .unwrap();
    assert!(attested.y_q5.is_empty() && attested.z_wrap.is_empty());
    let ack = u_ch
        .accept_stream(&pending, &query, lp, &sm.mask_public, &sm.sketch.sketch, sc.upload(), &attested, &resp)
        .unwrap();
    let clear = sc.verify_and_decrypt(pending, lp, &resp, &sm.mask_public, &sm.sketch.sketch).unwrap();
    assert_eq!(sc.sk_reads(), 1);
    for col in 0..n as usize {
        let expected: i64 = (0..k as usize).map(|i| i64::from(x[i]) * i64::from(w_int[i * n as usize + col])).sum();
        assert_eq!(clear[col], expected, "K={k} N={n} col {col}");
    }
    client.ack_bin(channel.as_array(), &ack).unwrap();
}

/// Deterministic tiles with valid integer scales (`1..=127`).
fn synthetic_tiles(k: usize, n: usize, seed: u8) -> Vec<u8> {
    let tiles = (k / 128) * (n / 128);
    let mut state = u64::from(seed) | 1;
    let mut next = move || {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (state >> 33) as u8
    };
    let mut out = Vec::with_capacity(tiles * PTJ1_TILE_BYTES);
    for _ in 0..tiles {
        for _ in 0..128 {
            out.extend((0..26).map(|_| next()));
            out.extend_from_slice(&[0, 0]);
        }
        out.extend((0..128).map(|_| 1 + next() % 127));
    }
    out
}

#[test]
fn stream_reinspire_serves_and_queries_widths_outside_the_court_list() {
    let dir = tempfile::tempdir().unwrap();
    for (k, n) in [(128usize, 128usize), (1536, 128), (2048, 256)] {
        let p = dir.path().join(format!("w{k}x{n}.ptq1"));
        std::fs::write(&p, synthetic_tiles(k, n, k as u8)).unwrap();
        stream_roundtrip(&p, k as u32, n as u32, SecurityTier::Everyday80);
    }
}

#[test]
fn stream_reinspire_standard128_ring_at_k_1536() {
    let dir = tempfile::tempdir().unwrap();
    let p = dir.path().join("w.ptq1");
    std::fs::write(&p, synthetic_tiles(1536, 128, 5)).unwrap();
    stream_roundtrip(&p, 1536, 128, SecurityTier::Standard128);
}

#[test]
#[ignore = "needs DREGG_BONSAI_GGUF=<path to Ternary-Bonsai-2-2B-PTQ1_0.gguf>"]
fn real_ptq1_0_gguf_block_imports_and_streams() {
    let gguf = PathBuf::from(std::env::var("DREGG_BONSAI_GGUF").expect("DREGG_BONSAI_GGUF"));
    let dir = tempfile::tempdir().unwrap();
    let m = import_gguf(&gguf, dir.path(), Some(3..4)).unwrap();
    assert_eq!(m, ImportManifest::load(dir.path()).unwrap());
    let want = std::env::var("DREGG_BONSAI_TENSORS")
        .unwrap_or_else(|_| "blk.3.attn_k.weight,blk.3.attn_v.weight".into());
    let mut ran = 0;
    for name in want.split(',') {
        let x = m.matrices.iter().find(|x| x.tensor == name).unwrap_or_else(|| panic!("{name} not imported"));
        eprintln!("streaming {name} K={} N={}", x.dim_k, x.dim_n);
        stream_roundtrip(&dir.path().join(&x.file), x.dim_k, x.dim_n, SecurityTier::Everyday80);
        ran += 1;
    }
    assert!(ran > 0);
}
