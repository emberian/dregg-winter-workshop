//! Sub-second zero-knowledge Pancake app-glue benchmark & demonstration:
//!
//! 1. **Zero-copy JWT claims slice decoder + `@blake3` (`Params::qrom_s()`, 128-bit QROM ZK):**
//!    secret 128-byte JWT payload in zero-copy memory, angelic `@witness` word offset guarded by
//!    `w_idx < 15`, branchless constant-time claim slice verification (`"\"role\":\"admin\""`),
//!    and 1-line `@blake3` FFI on the exact same slice.
//! 2. **Zero-copy dCBOR / COSE_Key ES256 slice decoder + `@sha256` & `@blake3` (`Params::qrom_s()`):**
//!    secret 77-byte CTAP2/RFC 9052 ES256 `COSE_Key` || 32-byte blind in zero-copy memory,
//!    all 13 dCBOR template bytes verified in 3 word assertions, composed with 1-line `@sha256`
//!    or `@blake3` FFI.
//! 3. **1-line `@chacha20_poly1305` FFI + Pancake plaintext header check (`Params::qrom_s()`):**
//!    secret 256-bit key + 64-byte plaintext verified against public `(nonce, aad, ct, tag)` and
//!    plaintext header predicate in one unified VOLE-in-the-head proof.
//!
//! Run with:
//! `cargo run --release -p panzk-zkvm --example zk_jwt_or_cose_glue`

use std::time::Instant;

use panzk_voleith::Params;
use panzk_xorand::chacha20::chacha20_poly1305_encrypt;
use panzk_zkvm::app_glue::{
    ChaCha20Poly1305Glue, CoseKeyCommitmentGlue, HashCoproc, JwtClaimsSliceGlue, encode_es256_cose_key,
};

fn main() {
    let params = Params::qrom_s();
    println!(
        "=== panzk-zkvm Zero-Knowledge App-Glue ({}, {:.2} QROM bits) ===",
        params.name,
        params.qrom_bits()
    );

    // 1. Zero-copy JWT claims slice decoder (`@witness` offset + `@blake3`)
    {
        let mut payload = *b"{\"iss\":\"https://auth.example.org\",\"sub\":\"user_42\",\"role\":\"admin\",\"aud\":\"panzk-app\",\"iat\":1735689600,\"exp\":1900000000,\"jti\":\"9f\"}";
        assert_eq!(payload.len(), 128);
        // Align a 16-byte (2-word) claim slice at word offset 6 (byte 48..64): `,"role":"admin",`
        let claim = b",\"role\":\"admin\",";
        assert_eq!(claim.len(), 16);
        let word_offset = 6u64;
        payload[48..64].copy_from_slice(claim);
        let digest = HashCoproc::Blake3.hash_bytes(&payload);

        let t_comp = Instant::now();
        let jwt = JwtClaimsSliceGlue::build(16, 2, HashCoproc::Blake3).expect("compile JWT+BLAKE3 glue");
        let comp_ms = t_comp.elapsed().as_secs_f64() * 1e3;
        let (pub_in, wit) = jwt.inputs_and_witness(&payload, claim, word_offset, &digest).expect("witness");

        let t_prove = Instant::now();
        let proof = jwt.compiled.prove(&params, &pub_in, &wit, [0x11; 32]).expect("prove JWT");
        let prove_ms = t_prove.elapsed().as_secs_f64() * 1e3;

        let t_verify = Instant::now();
        jwt.compiled.verify(&params, &pub_in, &proof).expect("verify JWT");
        let verify_ms = t_verify.elapsed().as_secs_f64() * 1e3;

        let bytes = jwt.compiled.proof_bytes(&params, &pub_in, &proof).expect("size");
        let st = jwt.compiled.stats();
        println!(
            "[1] JWT zero-copy (@witness + @blake3, 128B): rows={} (glue={} + coproc={}), compile={comp_ms:.1}ms, prove={prove_ms:.1}ms, verify={verify_ms:.1}ms, proof={:.2} KB",
            st.total_rows,
            st.glue_rows,
            st.coproc_rows,
            bytes as f64 / 1024.0
        );
    }

    // 2. Zero-copy dCBOR / COSE_Key ES256 slice decoder + `@blake3` and `@sha256`
    for (idx, hash) in [(2, HashCoproc::Blake3), (3, HashCoproc::Sha256)] {
        let qx = [0x42u8; 32];
        let qy = [0x99u8; 32];
        let cose_key = encode_es256_cose_key(&qx, &qy);
        let blind = [0xABu8; 32];
        let mut preimage = Vec::with_capacity(109);
        preimage.extend_from_slice(&cose_key);
        preimage.extend_from_slice(&blind);
        let commit = hash.hash_bytes(&preimage);

        let t_comp = Instant::now();
        let cose = CoseKeyCommitmentGlue::build(hash).expect("compile COSE glue");
        let comp_ms = t_comp.elapsed().as_secs_f64() * 1e3;
        let (pub_in, wit) = cose.inputs_and_witness(&cose_key, &blind, &commit);

        let t_prove = Instant::now();
        let proof = cose.compiled.prove(&params, &pub_in, &wit, [0x22 + idx as u8; 32]).expect("prove COSE");
        let prove_ms = t_prove.elapsed().as_secs_f64() * 1e3;

        let t_verify = Instant::now();
        cose.compiled.verify(&params, &pub_in, &proof).expect("verify COSE");
        let verify_ms = t_verify.elapsed().as_secs_f64() * 1e3;

        let bytes = cose.compiled.proof_bytes(&params, &pub_in, &proof).expect("size");
        let st = cose.compiled.stats();
        println!(
            "[{idx}] COSE_Key ES256 zero-copy ({hash:?}, 109B): rows={} (glue={} + coproc={}), compile={comp_ms:.1}ms, prove={prove_ms:.1}ms, verify={verify_ms:.1}ms, proof={:.2} KB",
            st.total_rows,
            st.glue_rows,
            st.coproc_rows,
            bytes as f64 / 1024.0
        );
    }

    // 3. 1-line `@chacha20_poly1305` FFI + Pancake plaintext header check
    {
        let key = [0x37u8; 32];
        let nonce = *b"panzk-nonce!";
        let aad = b"header:v1;alg=chacha20-poly1305!"; // 32 bytes
        let plaintext = b"PANZK001{\"grant\":\"read:vault\",\"scope\":\"zero-copy-aead-demo!!\"}!"; // 64 bytes
        let (ct, tag) = chacha20_poly1305_encrypt(&key, &nonce, aad, plaintext);

        let t_comp = Instant::now();
        let aead = ChaCha20Poly1305Glue::build(aad.len(), plaintext.len()).expect("compile AEAD glue");
        let comp_ms = t_comp.elapsed().as_secs_f64() * 1e3;
        let (pub_in, wit) = aead
            .inputs_and_witness(&key, &nonce, aad, plaintext, &ct, &tag)
            .expect("aead witness");

        let t_prove = Instant::now();
        let proof = aead.compiled.prove(&params, &pub_in, &wit, [0x44; 32]).expect("prove AEAD");
        let prove_ms = t_prove.elapsed().as_secs_f64() * 1e3;

        let t_verify = Instant::now();
        aead.compiled.verify(&params, &pub_in, &proof).expect("verify AEAD");
        let verify_ms = t_verify.elapsed().as_secs_f64() * 1e3;

        let bytes = aead.compiled.proof_bytes(&params, &pub_in, &proof).expect("size");
        let st = aead.compiled.stats();
        println!(
            "[4] ChaCha20-Poly1305 1-line FFI (32B AAD + 64B PT): rows={} (glue={} + coproc={}), compile={comp_ms:.1}ms, prove={prove_ms:.1}ms, verify={verify_ms:.1}ms, proof={:.2} KB",
            st.total_rows,
            st.glue_rows,
            st.coproc_rows,
            bytes as f64 / 1024.0
        );
    }
}
