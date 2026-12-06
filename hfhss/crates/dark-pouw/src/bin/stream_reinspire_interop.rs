// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Executable cross-language Rust <-> C++ `StreamReinsPIRe` & signed Ed448 `WorkerReceipt`
//! byte-for-byte interoperability verifier, plus a strict Ed448 verdict-parity corpus
//! (`dregg_id::ed448` against the C++ `ed448_verify_strict`).
//!
//! Usage:
//!   stream_reinspire_interop --cpp-bin /path/to/llama-dark-pouw-test-stream [--gpu] [--everyday80]

use dark_pouw::bonsai_ternary_pouw::IntWeight;
use dark_pouw::proof_freivalds::weight_digest_i8;
use dark_pouw::stream_reinspire::{
    verify_y_col_opening, y_col_merkle_root, DirectStreamSketch, KskUpload, StreamParams,
    StreamQuery, StreamReinsPireProfile, StreamReject, StreamResponse, StreamServerLayer,
    StreamSession, WorkerReceipt, YColOpening, Q_STREAM, WORKER_RECEIPT_WIRE_BYTES,
};
use dark_pouw::xof::{Digest, SeedSource};
use dregg_id::ed448::{self, Ed448Signature, Ed448SigningKey, Ed448VerifyingKey};
use sha2::{Digest as Sha2Digest, Sha256};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

struct SplitMix64(u64);
impl SplitMix64 {
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
}

fn clear_product(x: &[i8], w: &IntWeight, rows: usize) -> Vec<i64> {
    let mut out = vec![0i64; rows * w.n];
    for t in 0..rows {
        for c in 0..w.n {
            let mut acc = 0i64;
            for k in 0..w.k {
                acc += x[t * w.k + k] as i64 * w.w[k * w.n + c] as i64;
            }
            out[t * w.n + c] = acc;
        }
    }
    out
}

fn read_u32(b: &[u8], off: &mut usize) -> u32 {
    let v = u32::from_le_bytes(b[*off..*off + 4].try_into().unwrap());
    *off += 4;
    v
}

fn read_u64(b: &[u8], off: &mut usize) -> u64 {
    let v = u64::from_le_bytes(b[*off..*off + 8].try_into().unwrap());
    *off += 8;
    v
}

fn read_arr32(b: &[u8], off: &mut usize) -> [u8; 32] {
    let v: [u8; 32] = b[*off..*off + 32].try_into().unwrap();
    *off += 32;
    v
}

fn run_forward_case(
    cpp_bin: &Path,
    tmp_dir: &Path,
    label: &str,
    p: StreamParams,
    k: usize,
    n_cols: usize,
    rows: usize,
    layer: u64,
    use_gpu: bool,
    rng: &mut SplitMix64,
) {
    let seed: Digest = [0x17u8; 32];
    let w_vals: Vec<i8> = (0..k * n_cols).map(|_| (rng.next_u64() % 11) as i8 - 5).collect();
    let iw = IntWeight::from_integers(k, n_cols, w_vals.clone()).expect("weight");
    let (server, mask) = StreamServerLayer::setup(&p, &seed, layer, &iw, rows).expect("server setup");
    let lp = &server.public;
    let sketch = DirectStreamSketch::build(lp, &iw, &SeedSource::FixedForBenchmark(b"interop-sketch")).expect("sketch");
    let session = StreamSession::new(&p, &seed, rows, &SeedSource::FixedForBenchmark(b"interop-client")).expect("session");

    let amp = lp.x_abs_max().clamp(1, 32) as u64;
    let x: Vec<i8> = (0..rows * k)
        .map(|_| ((rng.next_u64() % (2 * amp + 1)) as i64 - amp as i64) as i8)
        .collect();
    let (query, pending) = session.encrypt(lp, &x).expect("encrypt");

    // Serialize KSKs and Query using canonical Rust wire codecs.
    let mut ksk_bytes = Vec::new();
    for u in session.upload() {
        let kb = u.to_bytes(&p);
        assert_eq!(kb.len(), p.upload_bytes_per_row());
        assert!(KskUpload::from_bytes(&kb, &p).unwrap() == *u);
        ksk_bytes.extend_from_slice(&kb);
    }
    let query_bytes = query.to_bytes();
    assert_eq!(StreamQuery::from_bytes(&query_bytes).unwrap().b, query.b);

    let worker_seed = [0x5Au8; ed448::SECRET_KEY_LEN];
    let manifest_root = [0xA5u8; 32];
    let seq = 42u64;
    let open_col = (n_cols as u32 / 2).min(n_cols as u32 - 1);

    // Build SRIQ binary request for C++ `--interop-respond`.
    let mut req = Vec::new();
    req.extend_from_slice(b"SRIQ");
    req.extend_from_slice(&(p.n as u32).to_le_bytes());
    req.extend_from_slice(&(p.z_bits as u32).to_le_bytes());
    req.extend_from_slice(&(p.ell as u32).to_le_bytes());
    req.push(if p.is_production() { 1 } else { 0 });
    req.extend_from_slice(&[0u8; 3]);
    req.extend_from_slice(&seed);
    req.extend_from_slice(&layer.to_le_bytes());
    req.extend_from_slice(&(k as u32).to_le_bytes());
    req.extend_from_slice(&(n_cols as u32).to_le_bytes());
    req.extend_from_slice(&(rows as u32).to_le_bytes());
    req.extend_from_slice(&(rows as u32).to_le_bytes()); // max_rows
    req.extend_from_slice(&worker_seed);
    req.extend_from_slice(&manifest_root);
    req.extend_from_slice(&seq.to_le_bytes());
    req.extend_from_slice(&open_col.to_le_bytes());
    for &v in &w_vals {
        req.push(v as u8);
    }
    req.extend_from_slice(&(ksk_bytes.len() as u32).to_le_bytes());
    req.extend_from_slice(&ksk_bytes);
    req.extend_from_slice(&(query_bytes.len() as u32).to_le_bytes());
    req.extend_from_slice(&query_bytes);

    let req_path = tmp_dir.join(format!("req_{label}.bin"));
    let resp_path = tmp_dir.join(format!("resp_{label}.bin"));
    fs::write(&req_path, &req).expect("write req");

    let mut cmd = Command::new(cpp_bin);
    cmd.arg("--interop-respond").arg(&req_path).arg(&resp_path);
    if use_gpu {
        cmd.arg("--gpu");
    }
    let out = cmd.output().expect("spawn cpp binary");
    if !out.status.success() {
        panic!(
            "C++ --interop-respond failed for {label} (gpu={use_gpu}):\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    }

    let raw = fs::read(&resp_path).expect("read resp");
    assert_eq!(&raw[0..4], b"SRIR", "bad SRIR magic");
    let mut off = 4usize;
    let cpp_w_digest = read_arr32(&raw, &mut off);
    let cpp_mask_digest = read_arr32(&raw, &mut off);
    let cpp_layer_digest = read_arr32(&raw, &mut off);
    let cpp_query_context = read_arr32(&raw, &mut off);
    let cpp_delta_bits = read_u32(&raw, &mut off);
    let cpp_noise_bound = read_u64(&raw, &mut off);
    let resp_len = read_u32(&raw, &mut off) as usize;
    let resp_bytes = &raw[off..off + resp_len];
    off += resp_len;
    let receipt_bytes = &raw[off..off + WORKER_RECEIPT_WIRE_BYTES];
    off += WORKER_RECEIPT_WIRE_BYTES;

    let op_seq = read_u64(&raw, &mut off);
    let op_col = read_u32(&raw, &mut off);
    let op_rows = read_u32(&raw, &mut off);
    let op_total_cols = read_u32(&raw, &mut off);
    let mut op_vals = Vec::with_capacity(op_rows as usize);
    for _ in 0..op_rows {
        op_vals.push(read_u64(&raw, &mut off));
    }
    let op_depth = read_u32(&raw, &mut off) as usize;
    let mut op_sibs = Vec::with_capacity(op_depth);
    for _ in 0..op_depth {
        op_sibs.push(read_arr32(&raw, &mut off));
    }
    assert_eq!(off, raw.len(), "trailing bytes in SRIR");

    // 1. Assert byte-exact digest & parameter agreement between C++ and Rust!
    assert_eq!(cpp_w_digest, weight_digest_i8(&iw.w, iw.k, iw.n), "{label}: w_digest mismatch");
    assert_eq!(cpp_mask_digest, lp.mask_digest, "{label}: mask_digest mismatch");
    assert_eq!(cpp_delta_bits, lp.delta_bits, "{label}: delta_bits mismatch");
    assert_eq!(cpp_noise_bound, lp.noise_bound, "{label}: noise_bound mismatch");
    assert_eq!(cpp_layer_digest, lp.digest(), "{label}: layer_digest mismatch");
    assert_eq!(cpp_query_context, lp.query_context(rows), "{label}: query_context mismatch");

    // 2. Decode canonical StreamResponse produced by C++ and cross-check against Rust reference server.
    let cpp_resp = StreamResponse::from_bytes(resp_bytes).expect("Rust decode C++ StreamResponse");
    assert_eq!(cpp_resp.y_root, StreamSession::audit_y_root(lp, &iw, &pending), "{label}: y_root mismatch");
    if n_cols <= 300 {
        let (rust_resp, _rec, _rmask) = server.respond(&iw, &query, session.upload()).expect("rust respond");
        assert!(cpp_resp == rust_resp, "{label}: C++ StreamResponse differs from Rust StreamResponse");
    }

    // 3. Verify the C++ Ed448 WorkerReceipt with dregg_id strict Ed448 + SHA-256 bindings.
    let rc = WorkerReceipt::from_bytes(receipt_bytes).expect("decode C++ WorkerReceipt");
    assert_eq!(rc.manifest_root, manifest_root, "{label}: receipt manifest_root");
    assert_eq!(rc.layer_idx, layer, "{label}: receipt layer_idx");
    assert_eq!(rc.seq, seq, "{label}: receipt seq");
    let expected_q_sha: [u8; 32] = Sha256::digest(&query_bytes).into();
    let expected_b_sha: [u8; 32] = Sha256::digest(resp_bytes).into();
    assert_eq!(rc.query_sha256, expected_q_sha, "{label}: receipt query_sha256");
    assert_eq!(rc.b_star_sha256, expected_b_sha, "{label}: receipt b_star_sha256");
    assert!(rc.verify_strict(), "{label}: dregg_id strict Ed448 rejected the C++ WorkerReceipt");

    // Ed448 is deterministic: the C++ key and signature equal the dregg_id signer byte for byte.
    let mut rust_signed = rc;
    rust_signed.sign_with_seed(&worker_seed);
    assert_eq!(rc.worker_pubkey, rust_signed.worker_pubkey, "{label}: Ed448 pubkey mismatch C++ vs Rust");
    assert_eq!(rc.signature, rust_signed.signature, "{label}: Ed448 signature mismatch C++ vs Rust");
    assert_eq!(rc.to_bytes(), rust_signed.to_bytes(), "{label}: WorkerReceipt wire mismatch C++ vs Rust");

    // Verify Y column Merkle opening emitted by C++!
    let opening = YColOpening {
        seq: op_seq,
        col: op_col,
        rows: op_rows,
        total_cols: op_total_cols,
        values: op_vals,
        siblings: op_sibs,
    };
    assert_eq!(opening.seq, seq);
    assert_eq!(opening.col, open_col);
    assert!(verify_y_col_opening(&rc.y_col_merkle_root, &opening), "{label}: YColOpening failed verification");
    let y_rust = server.scan(&iw, &query).expect("rust scan");
    assert_eq!(rc.y_col_merkle_root, y_col_merkle_root(rows, n_cols, &y_rust), "{label}: y_col_merkle_root mismatch");
    for r in 0..rows {
        assert_eq!(opening.values[r], y_rust[r * n_cols + open_col as usize], "{label}: opened Y value mismatch");
    }

    // 4. Reject tampered C++ b* with 0 secret-key reads!
    {
        let mut bad = cpp_resp.clone();
        bad.b_star[0] = (bad.b_star[0] + 1) % Q_STREAM;
        let bad_sketch = DirectStreamSketch::build(lp, &iw, &SeedSource::FixedForBenchmark(b"interop-sketch-bad")).unwrap();
        let tmp_sess = StreamSession::new(&p, &seed, rows, &SeedSource::FixedForBenchmark(b"interop-client")).unwrap();
        let (_q2, p2) = tmp_sess.encrypt(lp, &x).unwrap();
        assert_eq!(
            tmp_sess.verify_and_decrypt(p2, lp, &bad, &mask, &bad_sketch).err(),
            Some(StreamReject::Direct)
        );
        assert_eq!(tmp_sess.sk_reads(), 0, "{label}: tampered C++ b* read secret key");
    }

    // 5. Verify honest C++ b* via Rust DirectStreamSketch and decrypt exact x * W!
    assert_eq!(session.sk_reads(), 0);
    let got = session
        .verify_and_decrypt(pending, lp, &cpp_resp, &mask, &sketch)
        .expect("Rust DirectStreamSketch accepted C++ b*");
    assert_eq!(session.sk_reads(), rows as u64);
    assert_eq!(got, clear_product(&x, &iw, rows), "{label}: decrypted product != clear x * W");

    println!(
        "[interop PASS] forward {label} (gpu={use_gpu}): n={} K={} N={} rows={} delta_bits={} resp={} B receipt={} B exact x*W verified!",
        p.n, k, n_cols, rows, lp.delta_bits, resp_bytes.len(), receipt_bytes.len()
    );
}

fn run_reverse_case(
    cpp_bin: &Path,
    tmp_dir: &Path,
    label: &str,
    p: StreamParams,
    k: usize,
    n_cols: usize,
    rows: usize,
    layer: u64,
    rng: &mut SplitMix64,
) {
    let seed: Digest = [0x29u8; 32];
    let noise_seed: Digest = [0x73u8; 32];
    let sketch_key: Digest = [0x91u8; 32];
    let w_vals: Vec<i8> = (0..k * n_cols).map(|_| (rng.next_u64() % 11) as i8 - 5).collect();
    let iw = IntWeight::from_integers(k, n_cols, w_vals.clone()).expect("weight");
    let (server, _mask) = StreamServerLayer::setup(&p, &seed, layer, &iw, rows).expect("setup");
    let lp = &server.public;

    // Build Rust StreamSession using the exact same `noise_seed` that C++ `stream_session` takes directly.
    // Re-derive the exact secrets using `StreamSession::new` with a fixed entropy? Note `StreamSession::new`
    // draws `noise_seed = entropy.draw(b"dark-pouw/stream-reinspire/session")`, so we pass that drawn
    // `noise_seed` directly to C++ `stream_session(p, seed, rows, noise_seed)`!
    let entropy = SeedSource::FixedForBenchmark(b"reverse-interop-session");
    let drawn_noise_seed = entropy.draw(b"dark-pouw/stream-reinspire/session");
    let _ = noise_seed;
    let session = StreamSession::new(&p, &seed, rows, &entropy).expect("session");
    let amp = lp.x_abs_max().clamp(1, 32) as u64;
    let x: Vec<i8> = (0..rows * k)
        .map(|_| ((rng.next_u64() % (2 * amp + 1)) as i64 - amp as i64) as i8)
        .collect();
    let (query, _pending) = session.encrypt(lp, &x).expect("encrypt");
    let (resp, _rec, _rmask) = server.respond(&iw, &query, session.upload()).expect("respond");

    let mut ksk_bytes = Vec::new();
    for u in session.upload() {
        ksk_bytes.extend_from_slice(&u.to_bytes(&p));
    }
    let query_bytes = query.to_bytes();
    let resp_bytes = resp.to_bytes();

    // Sign a WorkerReceipt in Rust with dregg_id Ed448 for C++ to verify strictly.
    let mut rc = WorkerReceipt {
        manifest_root: [0x3Cu8; 32],
        layer_idx: layer,
        query_sha256: Sha256::digest(&query_bytes).into(),
        b_star_sha256: Sha256::digest(&resp_bytes).into(),
        y_col_merkle_root: y_col_merkle_root(rows, n_cols, &server.scan(&iw, &query).unwrap()),
        seq: 99,
        worker_pubkey: [0; ed448::PUBLIC_KEY_LEN],
        signature: [0; ed448::SIGNATURE_LEN],
    };
    rc.sign_with_seed(&[0xC3u8; ed448::SECRET_KEY_LEN]);
    let rc_bytes = rc.to_bytes();

    let mut vec_buf = Vec::new();
    vec_buf.extend_from_slice(b"SRIC");
    vec_buf.extend_from_slice(&(p.n as u32).to_le_bytes());
    vec_buf.extend_from_slice(&(p.z_bits as u32).to_le_bytes());
    vec_buf.extend_from_slice(&(p.ell as u32).to_le_bytes());
    vec_buf.push(if p.is_production() { 1 } else { 0 });
    vec_buf.extend_from_slice(&[0u8; 3]);
    vec_buf.extend_from_slice(&seed);
    vec_buf.extend_from_slice(&drawn_noise_seed);
    vec_buf.extend_from_slice(&sketch_key);
    vec_buf.extend_from_slice(&layer.to_le_bytes());
    vec_buf.extend_from_slice(&(k as u32).to_le_bytes());
    vec_buf.extend_from_slice(&(n_cols as u32).to_le_bytes());
    vec_buf.extend_from_slice(&(rows as u32).to_le_bytes());
    for &v in &w_vals {
        vec_buf.push(v as u8);
    }
    for &v in &x {
        vec_buf.push(v as u8);
    }
    vec_buf.extend_from_slice(&(ksk_bytes.len() as u32).to_le_bytes());
    vec_buf.extend_from_slice(&ksk_bytes);
    vec_buf.extend_from_slice(&(query_bytes.len() as u32).to_le_bytes());
    vec_buf.extend_from_slice(&query_bytes);
    vec_buf.extend_from_slice(&(resp_bytes.len() as u32).to_le_bytes());
    vec_buf.extend_from_slice(&resp_bytes);
    vec_buf.extend_from_slice(&rc_bytes);

    let vec_path = tmp_dir.join(format!("rev_{label}.bin"));
    fs::write(&vec_path, &vec_buf).expect("write rev vec");

    // The same vector with one signature byte flipped must be refused by the C++ strict verifier, and only there.
    let mut bad_buf = vec_buf.clone();
    let last = bad_buf.len() - 1;
    bad_buf[last - 60] ^= 0x01;
    let bad_path = tmp_dir.join(format!("rev_{label}_badsig.bin"));
    fs::write(&bad_path, &bad_buf).expect("write tampered rev vec");
    let bad = Command::new(cpp_bin).arg("--interop-client-check").arg(&bad_path).output().expect("spawn cpp binary");
    assert!(!bad.status.success(), "{label}: C++ accepted a WorkerReceipt with a flipped signature byte");
    assert!(
        String::from_utf8_lossy(&bad.stderr).contains("ed448_verify_strict rejected Rust-signed WorkerReceipt"),
        "{label}: C++ refused the tampered vector for another reason: {}",
        String::from_utf8_lossy(&bad.stderr)
    );

    let out = Command::new(cpp_bin)
        .arg("--interop-client-check")
        .arg(&vec_path)
        .output()
        .expect("spawn cpp binary");
    if !out.status.success() {
        panic!(
            "C++ --interop-client-check failed for {label}:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    }
    println!(
        "[interop PASS] reverse {label}: C++ client KSK/Query/Sketch/Decrypt & Ed448 verify_strict == Rust byte-for-byte!"
    );
}

/// Adds `L` to the 57-byte scalar `S` of a signature (`S + L < 2^447`).
fn add_l(sig: &mut [u8; ed448::SIGNATURE_LEN]) {
    const L_LE: [u8; 57] = [
        0xf3, 0x44, 0x58, 0xab, 0x92, 0xc2, 0x78, 0x23, 0x55, 0x8f, 0xc5, 0x8d, 0x72, 0xc2, 0x6c, 0x21, 0x90, 0x36, 0xd6,
        0xae, 0x49, 0xdb, 0x4e, 0xc4, 0xe9, 0x23, 0xca, 0x7c, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x3f, 0x00,
    ];
    let mut carry = 0u16;
    for i in 0..57 {
        let v = sig[57 + i] as u16 + L_LE[i] as u16 + carry;
        sig[57 + i] = v as u8;
        carry = v >> 8;
    }
}

/// Strict Ed448 verdict parity: a corpus of honest and mutated `(pk, sig, msg)` triples, each with the
/// `dregg_id` verdict, is checked by the C++ binary, which fails on any differing verdict. C++ signatures of
/// the same messages must also equal the `dregg_id` ones byte for byte.
fn run_ed448_parity(cpp_bin: &Path, tmp_dir: &Path, rng: &mut SplitMix64) {
    const P_ENC: [u8; 57] = {
        let mut b = [0xffu8; 57];
        b[28] = 0xfe;
        b[56] = 0;
        b
    };
    let small_order: [[u8; 57]; 4] = {
        let mut id = [0u8; 57];
        id[0] = 1;
        let mut neg1 = P_ENC;
        neg1[0] = 0xfe;
        let mut x1 = [0u8; 57];
        x1[56] = 0x80;
        [id, neg1, x1, [0u8; 57]]
    };
    let mut corpus = Vec::new();
    let (mut total, mut accepted) = (0usize, 0usize);
    let mut push = |pk: &[u8; 57], sig: &[u8; 114], msg: &[u8]| {
        let ok = Ed448VerifyingKey::from_bytes(*pk)
            .and_then(|vk| vk.verify_strict(msg, &Ed448Signature(*sig)))
            .is_ok();
        corpus.push(ok as u8);
        corpus.extend_from_slice(pk);
        corpus.extend_from_slice(sig);
        corpus.extend_from_slice(&(msg.len() as u32).to_le_bytes());
        corpus.extend_from_slice(msg);
        total += 1;
        accepted += ok as usize;
    };
    for case in 0..24usize {
        let mut seed = [0u8; ed448::SECRET_KEY_LEN];
        seed.iter_mut().for_each(|b| *b = rng.next_u64() as u8);
        let msg: Vec<u8> = (0..(case * 37) % 300).map(|_| rng.next_u64() as u8).collect();
        let sk = Ed448SigningKey::from_seed(seed);
        let pk = sk.verifying_key().0;
        let sig = sk.sign(&msg).0;

        // C++ derives the same key and the same deterministic signature.
        let seed_hex: String = seed.iter().map(|b| format!("{b:02x}")).collect();
        let msg_hex: String = msg.iter().map(|b| format!("{b:02x}")).collect();
        let out = Command::new(cpp_bin).arg("--ed448-sign").arg(&seed_hex).arg(&msg_hex).output().expect("spawn cpp binary");
        assert!(out.status.success(), "C++ --ed448-sign failed: {}", String::from_utf8_lossy(&out.stderr));
        let want: String = format!(
            "{} {}\n",
            pk.iter().map(|b| format!("{b:02x}")).collect::<String>(),
            sig.iter().map(|b| format!("{b:02x}")).collect::<String>()
        );
        assert_eq!(String::from_utf8_lossy(&out.stdout), want, "case {case}: C++ Ed448 key/signature != dregg_id");

        push(&pk, &sig, &msg);
        let mut bad = sig;
        bad[(case * 13) % 114] ^= 1 << (case % 8);
        push(&pk, &bad, &msg);
        let mut s_plus_l = sig;
        add_l(&mut s_plus_l);
        push(&pk, &s_plus_l, &msg);
        let mut top = sig;
        top[113] = 1;
        push(&pk, &top, &msg);
        let mut bad_pk = pk;
        bad_pk[case % 56] ^= 0x04;
        push(&bad_pk, &sig, &msg);
        let mut stray = pk;
        stray[56] |= 1 << (case % 7);
        push(&stray, &sig, &msg);
        let t = small_order[case % 4];
        push(&t, &sig, &msg);
        let mut r_small = sig;
        r_small[..57].copy_from_slice(&t);
        push(&pk, &r_small, &msg);
        push(&P_ENC, &sig, &msg);
        let mut r_noncanon = sig;
        r_noncanon[..57].copy_from_slice(&P_ENC);
        push(&pk, &r_noncanon, &msg);
        let mut random_r = sig;
        random_r[..56].iter_mut().for_each(|b| *b = rng.next_u64() as u8);
        push(&pk, &random_r, &msg);
        let mut other_msg = msg.clone();
        other_msg.push(case as u8);
        push(&pk, &sig, &other_msg);
    }
    let path = tmp_dir.join("ed448_corpus.bin");
    fs::write(&path, &corpus).expect("write corpus");
    let out = Command::new(cpp_bin).arg("--ed448-corpus").arg(&path).output().expect("spawn cpp binary");
    assert!(
        out.status.success(),
        "C++ strict Ed448 verdicts differ from dregg_id:\n{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(accepted > 0 && accepted < total);
    println!(
        "[interop PASS] Ed448 parity: 24 C++ keys/signatures == dregg_id byte-for-byte; {total} strict verdicts equal ({accepted} accept); C++ says: {}",
        String::from_utf8_lossy(&out.stdout).trim()
    );
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let mut cpp_bin: Option<PathBuf> = None;
    let mut use_gpu = false;
    let mut run_everyday80 = false;
    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--cpp-bin" => {
                i += 1;
                cpp_bin = Some(PathBuf::from(&args[i]));
            }
            "--gpu" => use_gpu = true,
            "--everyday80" => run_everyday80 = true,
            other => panic!("unknown arg: {other}"),
        }
        i += 1;
    }
    let cpp_bin = cpp_bin.expect("pass --cpp-bin <path/to/llama-dark-pouw-test-stream>");
    let tmp_dir = std::env::temp_dir().join(format!("dpw-interop-{}", std::process::id()));
    fs::create_dir_all(&tmp_dir).expect("mkdir tmp");

    let mut rng = SplitMix64(0x2026_1205_0000_0003);

    run_ed448_parity(&cpp_bin, &tmp_dir, &mut rng);

    // 1. Small ring (n=32, ragged K/N, multi-row): forward (CPU) + reverse
    let p32 = StreamParams::insecure_test(32);
    run_forward_case(&cpp_bin, &tmp_dir, "n32_cpu", p32, 70, 90, 3, 11, false, &mut rng);
    run_reverse_case(&cpp_bin, &tmp_dir, "n32_rev", p32, 70, 90, 3, 11, &mut rng);

    // 2. GPU-supported ring (n=256, ragged N, multi-row): forward (CPU + optional GPU) + reverse
    let p256 = StreamParams::insecure_test(256);
    run_forward_case(&cpp_bin, &tmp_dir, "n256_cpu", p256, 512, 300, 2, 17, false, &mut rng);
    if use_gpu {
        run_forward_case(&cpp_bin, &tmp_dir, "n256_gpu", p256, 512, 300, 2, 17, true, &mut rng);
    }
    run_reverse_case(&cpp_bin, &tmp_dir, "n256_rev", p256, 512, 300, 2, 17, &mut rng);

    // 3. Shipping Everyday80 profile (n=2048): forward on GPU (or CPU)
    if run_everyday80 {
        let pev = StreamReinsPireProfile::Everyday80.params();
        run_forward_case(&cpp_bin, &tmp_dir, "everyday80", pev, 2048, 2048, 1, 23, use_gpu, &mut rng);
    }

    let _ = fs::remove_dir_all(&tmp_dir);
    println!("stream_reinspire_interop ALL PASS");
}
