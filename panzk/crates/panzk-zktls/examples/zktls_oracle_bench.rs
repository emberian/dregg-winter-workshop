//! Release benchmark for `panzk-zktls`: word-spine `ChaCha20-Poly1305` record proofs
//! (`WordAndCo` ChaCha20 + `IntMul130` Poly1305) at `Everyday80` and `Standard128`, and the
//! notarized oracle receipt (proxy `ML-DSA-44` attestation, public header window) at
//! `Standard128`: prove and verify latency and exact proof bytes.

use std::time::Instant;

use dsig_field::rng::XofRng;
use panzk_zktls::aead::chacha20_poly1305_encrypt;
use panzk_zktls::{
    BinZkProfile, ProxyProvenancePolicy, ProxyTranscriptAttestation, WordChaChaPolyReceipt,
    prove_notarized_oracle_response, prove_tls_record_word_spine, proxy_key_hash, request_commitment, tls13_record_aad,
    verify_notarized_oracle_response, verify_tls_record_word_spine, word_chacha_poly_stats,
};
use dsig_mldsa::{MlDsaLevel, ml_dsa_keygen_from_seed, ml_dsa_sign_deterministic};

#[allow(clippy::too_many_arguments)]
fn bench_word_spine_record(
    rec_label: &str,
    key: &[u8; 32],
    nonce: &[u8; 12],
    aad: &[u8],
    ct: &[u8],
    tag: &[u8; 16],
    pt: &[u8],
    warm_iters: usize,
) {
    let (word_count, word_entries, n_poly, bit_vars) = word_chacha_poly_stats(aad, ct).unwrap();
    println!(
        "\n[Word-Spine ({rec_label}: {}B pt, {} words, {} word rows, {} IntMul130s, table 2^{} bits)]",
        pt.len(),
        word_count,
        word_entries,
        n_poly,
        bit_vars
    );
    for (tier_name, profile) in [
        ("Everyday80 (default)", BinZkProfile::Everyday80),
        ("Standard128 (QROM-128)", BinZkProfile::Standard128),
    ] {
        let mut rng = XofRng::from_seed([0xA1 ^ profile.id(); 32]);
        let tp_cold = Instant::now();
        let receipt = prove_tls_record_word_spine(key, nonce, aad, ct, tag, pt, profile, &mut rng)
            .expect("Word-Spine prove");
        let cold_p_ms = tp_cold.elapsed().as_secs_f64() * 1e3;

        let tv_cold = Instant::now();
        verify_tls_record_word_spine(nonce, aad, ct, tag, pt.len(), profile, &receipt)
            .expect("Word-Spine verify");
        let cold_v_ms = tv_cold.elapsed().as_secs_f64() * 1e3;

        let mut warm_p = 0.0;
        let mut warm_v = 0.0;
        for i in 0..warm_iters {
            let mut r = XofRng::from_seed([0xB0 + i as u8 + 16 * profile.id(); 32]);
            let tp = Instant::now();
            let rec = prove_tls_record_word_spine(key, nonce, aad, ct, tag, pt, profile, &mut r).unwrap();
            warm_p += tp.elapsed().as_secs_f64() * 1e3;
            let tv = Instant::now();
            verify_tls_record_word_spine(nonce, aad, ct, tag, pt.len(), profile, &rec).unwrap();
            warm_v += tv.elapsed().as_secs_f64() * 1e3;
        }
        let wire = receipt.to_bytes();
        let dec = WordChaChaPolyReceipt::from_bytes(&wire).expect("WordChaChaPolyReceipt roundtrip");
        assert_eq!(dec, receipt);
        println!(
            "  [{tier_name}]\n    cold prove:  {:.2} ms | warm prove ({}x avg):  {:.2} ms\n    cold verify: {:.2} ms | warm verify ({}x avg): {:.2} ms\n    proof bytes: word={} B, intmul={} B, wiring={} B, opening={} B | raw_sum={} B, serialized={} B ({:.2} KiB)",
            cold_p_ms,
            warm_iters,
            warm_p / warm_iters as f64,
            cold_v_ms,
            warm_iters,
            warm_v / warm_iters as f64,
            receipt.word_proof.inner().byte_len() + receipt.word_proof.added_bytes(),
            receipt.intmul_proof.inner().byte_len() + receipt.intmul_proof.added_bytes(),
            receipt.wiring_proof.inner().byte_len() + receipt.wiring_proof.added_bytes(),
            receipt.opening.byte_len(),
            receipt.byte_len(),
            wire.len(),
            wire.len() as f64 / 1024.0
        );
    }
}

fn bench_notarized_oracle_response(key: &[u8; 32], nonce: &[u8; 12], pt: &[u8], attested: &[u8]) {
    const SNI: &[u8] = b"price.oracle.example";
    const REQUEST: &[u8] = b"GET /v1/price";
    const NOW: u64 = 1_765_152_000;
    let profile = BinZkProfile::Standard128;
    let aad = tls13_record_aad(pt.len()).unwrap();
    let (ct, tag) = chacha20_poly1305_encrypt(key, nonce, &aad, pt);
    let body_offset = pt.windows(4).position(|w| w == b"\r\n\r\n").unwrap() + 4;
    let at = pt[body_offset..].windows(attested.len()).position(|w| w == attested).unwrap();

    let (proxy_pk, proxy_sk) = ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa44, &[0x11; 32]);
    let ts = Instant::now();
    let attestation = ProxyTranscriptAttestation::issue(&proxy_pk, SNI, NOW, 1, request_commitment(REQUEST), nonce, &aad, &ct, &tag, |m, c| {
        ml_dsa_sign_deterministic(&proxy_sk, m, c)
    })
    .expect("proxy attestation");
    let attest_ms = ts.elapsed().as_secs_f64() * 1e3;
    let policy = ProxyProvenancePolicy {
        proxy_key_hash: proxy_key_hash(&proxy_pk),
        sni_hostname: SNI.to_vec(),
        min_timestamp: NOW - 300,
        max_timestamp: NOW + 300,
        expected_request_commitment: Some(request_commitment(REQUEST)),
        expected_record_seq: Some(1),
    };

    let mut rng = XofRng::from_seed([0xC7; 32]);
    let tp = Instant::now();
    let receipt =
        prove_notarized_oracle_response(key, nonce, &ct, &tag, pt, at..at + attested.len(), &attestation, profile, &mut rng)
            .expect("notarized prove");
    let prove_ms = tp.elapsed().as_secs_f64() * 1e3;
    let tv = Instant::now();
    let framing = verify_notarized_oracle_response(&policy, nonce, &ct, &tag, at, attested, profile, &receipt)
        .expect("notarized verify");
    let verify_ms = tv.elapsed().as_secs_f64() * 1e3;
    println!(
        "\n[Notarized oracle response ({}B pt, {}B public header window, {}B body, Standard128)]\n    proxy attest (sign + self-check): {:.2} ms\n    prove: {:.2} ms | verify (ML-DSA-44 + framing + proof): {:.2} ms\n    bytes: proof={} B, attestation={} B (pk {} + sig {})",
        pt.len(),
        receipt.header_window.len(),
        framing.content_length,
        attest_ms,
        prove_ms,
        verify_ms,
        receipt.receipt.to_bytes().len(),
        attestation.proxy_public_key.len() + attestation.signature.len() + attestation.sni_hostname.len() + 48,
        attestation.proxy_public_key.len(),
        attestation.signature.len(),
    );
}

fn main() {
    let body = b"{\"mint\":\"So11111111111111111111111111111111111111112\",\"price\":\"187.42\",\"ts\":1765152000}";
    let mut pt = format!("HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\n\r\n", body.len()).into_bytes();
    pt.extend_from_slice(body);
    pt.push(0x17);
    let key = [0x44u8; 32];
    let nonce = *b"tls13_bench1";
    let aad = tls13_record_aad(pt.len()).unwrap();
    let (ct, tag) = chacha20_poly1305_encrypt(&key, &nonce, &aad, &pt);
    bench_word_spine_record("HTTP 200 OK oracle record", &key, &nonce, &aad, &ct, &tag, &pt, 3);
    bench_notarized_oracle_response(&key, &nonce, &pt, b"\"price\":\"187.42\"");
}
