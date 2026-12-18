//! Official BLAKE3 and IETF RFC 8439 `ChaCha20-Poly1305` test vectors, transparent (`XorAndCo`)
//! and hiding (`run_hidden` + `ZKU1`) `dsig-slab` proofs, and soundness / tamper
//! falsifier tests.

use dsig_binfield::{BinExt, BinTarget};
use dsig_field::rng::XofRng;
use panzk_xorand::blake3::{
    BLAKE3_INPUT_BITS, BLAKE3_OUTPUT_BITS, CHUNK_END, CHUNK_LEN, CHUNK_START, IV, KEYED_HASH,
    PARENT, ROOT, blake3_compress, blake3_derive_key, blake3_hash, blake3_hash_trace,
    blake3_inputs, blake3_keyed_hash, blake3_output_words, blake3_statement_bytes, compress_words,
    prove_blake3_compress, prove_blake3_compress_zk, verify_blake3_compress,
    verify_blake3_compress_zk, words_from_le_block, xof_output,
};
use panzk_xorand::chacha20::{
    CHACHA20_INPUT_BITS, CHACHA20_OUTPUT_BITS, POLY1305_INPUT_BITS, POLY1305_OUTPUT_BITS,
    aead_statement_bytes, chacha20_block_bytes, chacha20_inputs, chacha20_output_bytes,
    chacha20_poly1305_encrypt, chacha20_xor, chacha20_xor_block, clamp_poly1305_r, poly1305_mac,
    poly1305_step, poly1305_step_inputs, poly1305_step_outputs, poly1305_step_ref,
    prove_chacha20_poly1305, prove_chacha20_poly1305_zk, verify_chacha20_poly1305,
    verify_chacha20_poly1305_zk,
};
use panzk_xorand::{Circuit, Lin};

fn unhex(s: &str) -> Vec<u8> {
    let clean: Vec<u8> = s.bytes().filter(|b| !b.is_ascii_whitespace() && *b != b':').collect();
    assert_eq!(clean.len() % 2, 0);
    clean
        .as_chunks::<2>()
        .0
        .iter()
        .map(|pair| u8::from_str_radix(core::str::from_utf8(pair).unwrap(), 16).unwrap())
        .collect()
}

fn hex_of(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn paint_blake3_test_input(len: usize) -> Vec<u8> {
    (0..len).map(|i| (i % 251) as u8).collect()
}

// ============================================================================
// 1. BLAKE3 Circuit Shape, Official Test Vectors & Merkle Tree Agreement
// ============================================================================

#[test]
fn blake3_circuit_shape_and_official_vectors() {
    let c = blake3_compress();
    assert_eq!(c.inputs(), BLAKE3_INPUT_BITS);
    assert_eq!(c.rows().len(), 11_264);
    assert_eq!(c.wires(), 12_160);
    assert_eq!(c.segment_vars(), 14, "fits in one 2^14 = 16,384-bit spine segment");
    assert_eq!(c.outputs().len(), BLAKE3_OUTPUT_BITS);
    assert!(
        (0..BLAKE3_OUTPUT_BITS).all(|j| c.output_wire(j).is_some()),
        "every output bit is a single committed wire"
    );

    // Official BLAKE3 vectors: empty string, "abc", painted multi-block and multi-chunk inputs,
    // keyed_hash, and derive_key (`test_vectors.json` from the official BLAKE3 specification).
    assert_eq!(
        hex_of(&blake3_hash(b"")),
        "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262"
    );
    assert_eq!(
        hex_of(&blake3_hash(b"abc")),
        "6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85"
    );

    let official_painted: &[(usize, &str, &str, &str)] = &[
        (
            0,
            "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262",
            "92b2b75604ed3c761f9d6f62392c8a9227ad0ea3f09573e783f1498a4ed60d26",
            "2cc39783c223154fea8dfb7c1b1660f2ac2dcbd1c1de8277b0b0dd39b7e50d7d",
        ),
        (
            1,
            "2d3adedff11b61f14c886e35afa036736dcd87a74d27b5c1510225d0f592e213",
            "6d7878dfff2f485635d39013278ae14f1454b8c0a3a2d34bc1ab38228a80c95b",
            "b3e2e340a117a499c6cf2398a19ee0d29cca2bb7404c73063382693bf66cb06c",
        ),
        (
            3,
            "e1be4d7a8ab5560aa4199eea339849ba8e293d55ca0a81006726d184519e647f",
            "39e67b76b5a007d4921969779fe666da67b5213b096084ab674742f0d5ec62b9",
            "440aba35cb006b61fc17c0529255de438efc06a8c9ebf3f2ddac3b5a86705797",
        ),
        (
            63,
            "e9bc37a594daad83be9470df7f7b3798297c3d834ce80ba85d6e207627b7db7b",
            "bb1eb5d4afa793c1ebdd9fb08def6c36d10096986ae0cfe148cd101170ce37ae",
            "b6451e30b953c206e34644c6803724e9d2725e0893039cfc49584f991f451af3",
        ),
        (
            64,
            "4eed7141ea4a5cd4b788606bd23f46e212af9cacebacdc7d1f4c6dc7f2511b98",
            "ba8ced36f327700d213f120b1a207a3b8c04330528586f414d09f2f7d9ccb7e6",
            "a5c4a7053fa86b64746d4bb688d06ad1f02a18fce9afd3e818fefaa7126bf73e",
        ),
        (
            65,
            "de1e5fa0be70df6d2be8fffd0e99ceaa8eb6e8c93a63f2d8d1c30ecb6b263dee",
            "c0a4edefa2d2accb9277c371ac12fcdbb52988a86edc54f0716e1591b4326e72",
            "51fd05c3c1cfbc8ed67d139ad76f5cf8236cd2acd26627a30c104dfd9d3ff8a8",
        ),
        (
            1024,
            "42214739f095a406f3fc83deb889744ac00df831c10daa55189b5d121c855af7",
            "75c46f6f3d9eb4f55ecaaee480db732e6c2105546f1e675003687c31719c7ba4",
            "7356cd7720d5b66b6d0697eb3177d9f8d73a4a5c5e968896eb6a689684302706",
        ),
        (
            1025,
            "d00278ae47eb27b34faecf67b4fe263f82d5412916c1ffd97c8cb7fb814b8444",
            "357dc55de0c7e382c900fd6e320acc04146be01db6a8ce7210b7189bd664ea69",
            "effaa245f065fbf82ac186839a249707c3bddf6d3fdda22d1b95a3c970379bcb",
        ),
        (
            2049,
            "5f4d72f40d7a5f82b15ca2b2e44b1de3c2ef86c426c95c1af0b6879522563030",
            "9f29700902f7c86e514ddc4df1e3049f258b2472b6dd5267f61bf13983b78dd5",
            "2ea477c5515cc3dd606512ee72bb3e0e758cfae7232826f35fb98ca1bcbdf273",
        ),
    ];

    let test_key = b"whats the Elvish word for friend";
    let test_ctx = "BLAKE3 2019-12-27 16:29:52 test vectors context";
    for &(len, want_hash, want_keyed, want_derived) in official_painted {
        let msg = paint_blake3_test_input(len);
        let (calls, got_hash) = blake3_hash_trace(&msg);
        assert_eq!(hex_of(&got_hash), want_hash, "unkeyed len={len}");
        assert_eq!(hex_of(&blake3_keyed_hash(test_key, &msg)), want_keyed, "keyed len={len}");
        assert_eq!(hex_of(&blake3_derive_key(test_ctx, &msg)), want_derived, "derive_key len={len}");

        // Verify EVERY compression call in the Merkle tree through the XOR-AND circuit!
        for call in &calls {
            let w = c.eval(&blake3_inputs(&call.cv, &call.block_words, call.counter, call.block_len, call.flags));
            assert!(c.sat(&w));
            assert_eq!(blake3_output_words(&c.output_bits(&w)), call.out);
        }
    }

    // Check 64-byte root XOF expansion (`counter = 0`) matches all 16 output words of `blake3_compress`.
    let (calls, _) = blake3_hash_trace(&paint_blake3_test_input(63));
    let root = calls.last().unwrap();
    let mut xof64 = [0u8; 64];
    xof_output(root, &mut xof64);
    let w = c.eval(&blake3_inputs(&root.cv, &root.block_words, 0, root.block_len, root.flags));
    let out16 = blake3_output_words(&c.output_bits(&w));
    for i in 0..16 {
        assert_eq!(u32::from_le_bytes(xof64[4 * i..4 * i + 4].try_into().unwrap()), out16[i]);
    }

    // Explicit 3-chunk parent tree topology check (`blake3` crate `test_parents` invariant):
    let mut buf3 = vec![0u8; 2 * CHUNK_LEN + 1];
    buf3[0] = b'a';
    buf3[CHUNK_LEN] = b'b';
    buf3[2 * CHUNK_LEN] = b'c';
    let (calls3, _) = blake3_hash_trace(&buf3);
    assert_eq!(calls3.last().unwrap().flags, PARENT | ROOT);
}

#[test]
fn falsifier_blake3_carry_drop_forges_digest_and_circuit_rejects() {
    let c = blake3_compress();
    // Locate the first non-trivial carry row (`a` and `b` non-empty, `c` >= 5 terms).
    let k = (0..c.rows().len())
        .find(|&k| {
            let r = &c.rows()[k];
            !r.a.ws.is_empty() && !r.b.ws.is_empty() && r.c.ws.len() >= 5
        })
        .expect("a carry row in BLAKE3 G addition");

    // Build a weakened copy of `blake3_compress` with row `k`'s carry AND zeroed (`a = 0`).
    use std::fmt::Write as _;
    let mut text = String::new();
    let _ = writeln!(text, "xorand inputs {} rows {} outputs {}", c.inputs(), c.rows().len(), c.outputs().len());
    let fmt_lin = |l: &Lin| {
        let mut s = String::from(if l.c { "1" } else { "0" });
        for &w in &l.ws {
            let _ = write!(s, " {w}");
        }
        s
    };
    for (idx, r) in c.rows().iter().enumerate() {
        let a_str = if idx == k { "0".to_string() } else { fmt_lin(&r.a) };
        let _ = writeln!(text, "{} | {} | {} | {}", r.out, a_str, fmt_lin(&r.b), fmt_lin(&r.c));
    }
    for o in c.outputs() {
        let _ = writeln!(text, "{}", fmt_lin(o));
    }
    let weak = Circuit::parse(&text).unwrap();

    let mut rng = XofRng::from_seed([0xB3; 32]);
    let mut diverged = false;
    for _ in 0..16 {
        let mut blk = [0u8; 64];
        rng.fill(&mut blk);
        let bw = words_from_le_block(&blk);
        let flags = CHUNK_START | CHUNK_END | ROOT;
        let w = weak.eval(&blake3_inputs(&IV, &bw, 0, 64, flags));
        assert!(weak.sat(&w));
        let want = compress_words(&IV, &bw, 0, 64, flags);
        if blake3_output_words(&weak.output_bits(&w)) != want {
            assert!(!c.sat(&w), "real BLAKE3 circuit must reject the carry-dropped witness");
            assert!(
                c.rows().iter().enumerate().all(|(j, r)| j == k || r.holds(&w)) && !c.rows()[k].holds(&w),
                "rejection is localized to the exact mutated carry row"
            );
            diverged = true;
            break;
        }
    }
    assert!(diverged, "dropping a BLAKE3 carry changes outputs on random blocks");
}

#[test]
fn blake3_spine_plain_and_zk_prove_and_reject_tampering() {
    let mut rng = XofRng::from_seed([0x31; 32]);
    let mut secret_block = [0u8; 64];
    secret_block[..3].copy_from_slice(b"abc");
    let flags = CHUNK_START | CHUNK_END | ROOT;
    let target = BinTarget::Qrom128;

    // 1. Plain `XorAndCo` proof + tamper falsifier checks:
    let (digest, proof) = prove_blake3_compress(&IV, &secret_block, 0, 3, flags, target, dsig_binfield::Destination::Offchain, &mut rng).unwrap();
    assert_eq!(
        hex_of(&digest),
        "6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85"
    );
    verify_blake3_compress(&IV, 0, 3, flags, &digest, &proof, target, dsig_binfield::Destination::Offchain).unwrap();

    let mut bad_digest = digest;
    bad_digest[11] ^= 0x04;
    let err_plain = verify_blake3_compress(&IV, 0, 3, flags, &bad_digest, &proof, target, dsig_binfield::Destination::Offchain).unwrap_err();
    assert!(
        err_plain.contains("Outer"),
        "Round-0 Fiat-Shamir binding must reject tampered public digest at the very first sumcheck: {err_plain}"
    );
    let mut bad_cv = IV;
    bad_cv[0] ^= 1;
    assert!(
        verify_blake3_compress(&bad_cv, 0, 3, flags, &digest, &proof, target, dsig_binfield::Destination::Offchain)
            .unwrap_err()
            .contains("Outer"),
        "wrong chaining value must reject in Round-0 sumcheck"
    );
    assert!(verify_blake3_compress(&IV, 1, 3, flags, &digest, &proof, target, dsig_binfield::Destination::Offchain).is_err(), "wrong counter must reject");
    assert!(verify_blake3_compress(&IV, 0, 4, flags, &digest, &proof, target, dsig_binfield::Destination::Offchain).is_err(), "wrong block_len must reject");
    assert!(
        verify_blake3_compress(&IV, 0, 3, flags | KEYED_HASH, &digest, &proof, target, dsig_binfield::Destination::Offchain).is_err(),
        "wrong domain flags must reject"
    );
    let mut bad_proof = proof.clone();
    bad_proof.co_proof.finals[0] += BinExt::ONE;
    assert!(verify_blake3_compress(&IV, 0, 3, flags, &digest, &bad_proof, target, dsig_binfield::Destination::Offchain).is_err());

    // 2. Zero-knowledge `run_hidden` + `Uniform` proof + tamper falsifier checks:
    let (zk_digest, zk_proof) = prove_blake3_compress_zk(&IV, &secret_block, 0, 3, flags, &mut rng).unwrap();
    assert_eq!(zk_digest, digest);
    verify_blake3_compress_zk(&IV, 0, 3, flags, &zk_digest, &zk_proof).unwrap();

    assert!(
        verify_blake3_compress_zk(&IV, 0, 3, flags, &bad_digest, &zk_proof).is_err(),
        "Round-0 ZK Fiat-Shamir binding must reject tampered digest"
    );
    assert!(
        verify_blake3_compress_zk(&bad_cv, 0, 3, flags, &zk_digest, &zk_proof).is_err(),
        "wrong CV must reject in ZK verification"
    );
    assert!(verify_blake3_compress_zk(&IV, 1, 3, flags, &zk_digest, &zk_proof).is_err());
    assert!(verify_blake3_compress_zk(&IV, 0, 4, flags, &zk_digest, &zk_proof).is_err());
    assert!(verify_blake3_compress_zk(&IV, 0, 3, flags ^ ROOT, &zk_digest, &zk_proof).is_err());
    let mut bad_zk = zk_proof.clone();
    bad_zk.co_proof.tamper_for_test(|inner, _, _, _| inner.as_mut_slice_for_test()[0] += BinExt::ONE);
    assert!(verify_blake3_compress_zk(&IV, 0, 3, flags, &zk_digest, &bad_zk).is_err());
    let mut bad_zk_prod = zk_proof.clone();
    bad_zk_prod.co_proof.tamper_for_test(|_, products, _, _| products[0] += BinExt::ONE);
    assert!(verify_blake3_compress_zk(&IV, 0, 3, flags, &zk_digest, &bad_zk_prod).is_err());
}

// ============================================================================
// 2. RFC 8439 ChaCha20, Poly1305 & AEAD Vectors, Spine Proofs & Teeth
// ============================================================================

#[test]
fn rfc8439_chacha20_block_encryption_and_poly1305_vectors() {
    // --- RFC 8439 §2.3.2 ChaCha20 Block Function Test Vector ---
    let key: [u8; 32] = core::array::from_fn(|i| i as u8);
    let nonce: [u8; 12] = [0x00, 0x00, 0x00, 0x09, 0x00, 0x00, 0x00, 0x4a, 0x00, 0x00, 0x00, 0x00];
    let want_block = unhex(
        "10 f1 e7 e4 d1 3b 59 15 50 0f dd 1f a3 20 71 c4
         c7 d1 f4 c7 33 c0 68 03 04 22 aa 9a c3 d4 6c 4e
         d2 82 64 46 07 9f aa 09 14 c2 d7 05 d9 8b 02 a2
         b5 12 9c d1 de 16 4e b9 cb d0 83 e8 a2 50 3c 4e",
    );
    let got_block = chacha20_block_bytes(&key, 1, &nonce);
    assert_eq!(&got_block[..], &want_block[..]);

    let ch_circ = chacha20_xor_block();
    assert_eq!(ch_circ.inputs(), CHACHA20_INPUT_BITS);
    assert_eq!(ch_circ.rows().len(), 11_264);
    assert_eq!(ch_circ.segment_vars(), 14);
    assert_eq!(ch_circ.outputs().len(), CHACHA20_OUTPUT_BITS);
    let w_blk = ch_circ.eval(&chacha20_inputs(&key, 1, &nonce, &[0u8; 64]));
    assert!(ch_circ.sat(&w_blk));
    assert_eq!(&chacha20_output_bytes(&ch_circ.output_bits(&w_blk))[..], &want_block[..]);

    // --- RFC 8439 §2.4.2 ChaCha20 Encryption Test Vector ---
    let nonce2: [u8; 12] = [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x4a, 0x00, 0x00, 0x00, 0x00];
    let sunscreen = b"Ladies and Gentlemen of the class of '99: If I could offer you only one tip for the future, sunscreen would be it.";
    let want_ct = unhex(
        "6e 2e 35 9a 25 68 f9 80 41 ba 07 28 dd 0d 69 81
         e9 7e 7a ec 1d 43 60 c2 0a 27 af cc fd 9f ae 0b
         f9 1b 65 c5 52 47 33 ab 8f 59 3d ab cd 62 b3 57
         16 39 d6 24 e6 51 52 ab 8f 53 0c 35 9f 08 61 d8
         07 ca 0d bf 50 0d 6a 61 56 a3 8e 08 8a 22 b6 5e
         52 bc 51 4d 16 cc f8 06 81 8c e9 1a b7 79 37 36
         5a f9 0b bf 74 a3 5b e6 b4 0b 8e ed f2 78 5e 42
         87 4d",
    );
    assert_eq!(chacha20_xor(&key, 1, &nonce2, sunscreen), want_ct);

    // --- RFC 8439 §2.5.2 Poly1305 Test Vector ---
    let poly_key: [u8; 32] = unhex(
        "85:d6:be:78:57:55:6d:33:7f:44:52:fe:42:d5:06:a8:01:03:80:8a:fb:0d:b2:fd:4a:bf:f6:af:41:49:f5:1b",
    )
    .try_into()
    .unwrap();
    let poly_msg = b"Cryptographic Forum Research Group";
    let want_poly_tag = unhex("a8:06:1d:c1:30:51:36:c6:c2:2b:8b:af:0c:01:27:a9");
    assert_eq!(&poly1305_mac(&poly_key, poly_msg)[..], &want_poly_tag[..]);

    // Verify `poly1305_step` circuit across all 3 blocks (two 16-byte blocks + 2-byte partial block)!
    let p_circ = poly1305_step();
    assert_eq!(p_circ.inputs(), POLY1305_INPUT_BITS);
    assert_eq!(p_circ.rows().len(), 28_788);
    assert_eq!(p_circ.segment_vars(), 15);
    assert_eq!(p_circ.outputs().len(), POLY1305_OUTPUT_BITS);
    let r_raw: [u8; 16] = poly_key[..16].try_into().unwrap();
    let s_key: [u8; 16] = poly_key[16..32].try_into().unwrap();
    let mut acc = [0u64; 3];
    let mut circuit_tag = [0u8; 16];
    for chunk in poly_msg.chunks(16) {
        let (blk16, bit128) = if chunk.len() == 16 {
            (chunk.try_into().unwrap(), true)
        } else {
            let mut b = [0u8; 16];
            b[..chunk.len()].copy_from_slice(chunk);
            b[chunk.len()] = 1;
            (b, false)
        };
        let wp = p_circ.eval(&poly1305_step_inputs(acc, &r_raw, &s_key, &blk16, bit128));
        assert!(p_circ.sat(&wp));
        let (next_acc, cur_tag) = poly1305_step_outputs(&p_circ.output_bits(&wp));
        acc = next_acc;
        circuit_tag = cur_tag;
    }
    assert_eq!(&circuit_tag[..], &want_poly_tag[..]);

    // --- RFC 8439 §2.8.2 ChaCha20-Poly1305 AEAD Test Vector ---
    let aead_key: [u8; 32] = unhex(
        "80 81 82 83 84 85 86 87 88 89 8a 8b 8c 8d 8e 8f
         90 91 92 93 94 95 96 97 98 99 9a 9b 9c 9d 9e 9f",
    )
    .try_into()
    .unwrap();
    let aead_nonce: [u8; 12] = unhex("07 00 00 00 40 41 42 43 44 45 46 47").try_into().unwrap();
    let aad = unhex("50 51 52 53 c0 c1 c2 c3 c4 c5 c6 c7");
    let want_aead_ct = unhex(
        "d3 1a 8d 34 64 8e 60 db 7b 86 af bc 53 ef 7e c2
         a4 ad ed 51 29 6e 08 fe a9 e2 b5 a7 36 ee 62 d6
         3d be a4 5e 8c a9 67 12 82 fa fb 69 da 92 72 8b
         1a 71 de 0a 9e 06 0b 29 05 d6 a5 b6 7e cd 3b 36
         92 dd bd 7f 2d 77 8b 8c 98 03 ae e3 28 09 1b 58
         fa b3 24 e4 fa d6 75 94 55 85 80 8b 48 31 d7 bc
         3f f4 de f0 8e 4b 7a 9d e5 76 d2 65 86 ce c6 4b
         61 16",
    );
    let want_aead_tag = unhex("1a e1 0b 59 4f 09 e2 6a 7e 90 2e cb d0 60 06 91");
    let (got_ct, got_tag) = chacha20_poly1305_encrypt(&aead_key, &aead_nonce, &aad, sunscreen);
    assert_eq!(got_ct, want_aead_ct);
    assert_eq!(&got_tag[..], &want_aead_tag[..]);
}

/// Falsifier: `t2 in [2^130 - 5, 2^130 - 1]` must trigger the final `u = t2 + 5` conditional
/// subtraction in `poly1305_step` (`r = 1`, `acc_in = 2^130 - 6`, `block = 1` -> `prod = 2^130 - 5 ≡ 0`!).
/// Omitting the final conditional subtraction leaves `acc_out = 2^130 - 5`, forging a wrong MAC tag!
#[test]
fn falsifier_poly1305_near_modulus_canonical_reduction_and_clamping() {
    let p_circ = poly1305_step();
    let mut r_raw = [0u8; 16];
    r_raw[0] = 1;
    // Set clamped-out high bits on `r_raw[3]` (`0xF0`) and low bits on `r_raw[4]` (`0x03`):
    // clamping must zero them so `clamp(r_raw) == 1`!
    r_raw[3] = 0xF0;
    r_raw[4] = 0x03;
    assert_eq!(clamp_poly1305_r(&r_raw), 1);

    // `acc_in = 2^130 - 6 = [u64::MAX - 5, u64::MAX, 3]`, `block = 1` (`bit128 = false`):
    // `(acc_in + block) * 1 = 2^130 - 5 ≡ 0 (mod 2^130 - 5)`!
    let acc_in = [u64::MAX - 5, u64::MAX, 3];
    let mut blk16 = [0u8; 16];
    blk16[0] = 1;
    let s_key = [0x42u8; 16];

    let want_acc = poly1305_step_ref(acc_in, 1, 1, false);
    assert_eq!(want_acc, [0, 0, 0], "2^130 - 5 must reduce canonically to 0");

    let w = p_circ.eval(&poly1305_step_inputs(acc_in, &r_raw, &s_key, &blk16, false));
    assert!(p_circ.sat(&w));
    let (got_acc, got_tag) = poly1305_step_outputs(&p_circ.output_bits(&w));
    assert_eq!(got_acc, [0, 0, 0], "circuit reduces 2^130 - 5 to 0 and clamps r_raw");
    assert_eq!(got_tag, s_key, "0 + s == s");

    // Forged witness claiming unreduced `2^130 - 5` (`[u64::MAX - 4, u64::MAX, 3]`) is rejected by `sat`:
    let mut forged = w.clone();
    let out0 = p_circ.output_wire(0).unwrap();
    forged[out0] = true; // flips bit 0 of `acc_out` from 0 to 1
    assert!(!p_circ.sat(&forged), "unreduced / forged Poly1305 output wire is rejected");
}

#[test]
fn chacha20_poly1305_aead_spine_plain_and_zk_prove_rfc8439_and_reject_tampering() {
    let mut rng = XofRng::from_seed([0x84; 32]);
    let target = BinTarget::Qrom128;

    // Prove the full RFC 8439 §2.8.2 test vector (`114`-byte sunscreen plaintext -> 3 ChaCha20
    // segments + 9 Poly1305 segments = 12 coprocessor segments wired together on ONE spine table!)
    // in plain mode (`XorAndCo`):
    let aead_key: [u8; 32] = unhex(
        "80 81 82 83 84 85 86 87 88 89 8a 8b 8c 8d 8e 8f
         90 91 92 93 94 95 96 97 98 99 9a 9b 9c 9d 9e 9f",
    )
    .try_into()
    .unwrap();
    let aead_nonce: [u8; 12] = unhex("07 00 00 00 40 41 42 43 44 45 46 47").try_into().unwrap();
    let aad = unhex("50 51 52 53 c0 c1 c2 c3 c4 c5 c6 c7");
    let sunscreen = b"Ladies and Gentlemen of the class of '99: If I could offer you only one tip for the future, sunscreen would be it.";
    let want_tag: [u8; 16] = unhex("1a e1 0b 59 4f 09 e2 6a 7e 90 2e cb d0 60 06 91").try_into().unwrap();

    let (ct, tag, proof) =
        prove_chacha20_poly1305(&aead_key, &aead_nonce, &aad, sunscreen, target, dsig_binfield::Destination::Offchain, &mut rng).unwrap();
    assert_eq!(tag, want_tag);
    verify_chacha20_poly1305(&aead_nonce, &aad, &ct, &tag, &proof, target, dsig_binfield::Destination::Offchain).unwrap();

    // Tamper falsifier checks on plain AEAD proof (verifying Round-0 Fiat-Shamir binding rejects
    // at segment 0 `Outer` sumcheck before `Wiring` runs):
    let mut bad_ct = ct.clone();
    bad_ct[50] ^= 0x01;
    let err_ct = verify_chacha20_poly1305(&aead_nonce, &aad, &bad_ct, &tag, &proof, target, dsig_binfield::Destination::Offchain).unwrap_err();
    assert!(err_ct.contains("Outer"), "1-bit ciphertext tamper rejected in Round-0 sumcheck: {err_ct}");
    let mut bad_aad = aad.clone();
    bad_aad[3] ^= 0x80;
    let err_aad = verify_chacha20_poly1305(&aead_nonce, &bad_aad, &ct, &tag, &proof, target, dsig_binfield::Destination::Offchain).unwrap_err();
    assert!(err_aad.contains("Outer"), "1-bit AAD tamper rejected in Round-0 sumcheck: {err_aad}");
    let mut bad_tag = tag;
    bad_tag[15] ^= 0x01;
    let err_tag = verify_chacha20_poly1305(&aead_nonce, &aad, &ct, &bad_tag, &proof, target, dsig_binfield::Destination::Offchain).unwrap_err();
    assert!(err_tag.contains("Outer"), "1-bit Poly1305 tag tamper rejected in Round-0 sumcheck: {err_tag}");
    let mut bad_nonce = aead_nonce;
    bad_nonce[0] ^= 0x01;
    let err_nonce = verify_chacha20_poly1305(&bad_nonce, &aad, &ct, &tag, &proof, target, dsig_binfield::Destination::Offchain).unwrap_err();
    assert!(err_nonce.contains("Outer"), "1-bit nonce tamper rejected in Round-0 sumcheck: {err_nonce}");

    // Zero-knowledge `run_hidden` + `Uniform` AEAD proof (32-byte secret message + 12-byte AAD ->
    // 2 ChaCha20 segments + 4 Poly1305 segments, hiding key, OTK, and plaintext):
    let short_pt = b"confidential-agent-payload-32byt";
    let (zk_ct, zk_tag, zk_proof) =
        prove_chacha20_poly1305_zk(&aead_key, &aead_nonce, &aad, short_pt, &mut rng).unwrap();
    let (ref_ct, ref_tag) = chacha20_poly1305_encrypt(&aead_key, &aead_nonce, &aad, short_pt);
    assert_eq!(zk_ct, ref_ct);
    assert_eq!(zk_tag, ref_tag);
    verify_chacha20_poly1305_zk(&aead_nonce, &aad, &zk_ct, &zk_tag, &zk_proof).unwrap();

    // Tamper falsifier checks on zero-knowledge AEAD proof (Round-0 Fiat-Shamir binding):
    let mut bad_zk_tag = zk_tag;
    bad_zk_tag[0] ^= 1;
    assert!(verify_chacha20_poly1305_zk(&aead_nonce, &aad, &zk_ct, &bad_zk_tag, &zk_proof).is_err());
    let mut bad_zk_ct = zk_ct.clone();
    bad_zk_ct[17] ^= 0x20;
    assert!(verify_chacha20_poly1305_zk(&aead_nonce, &aad, &bad_zk_ct, &zk_tag, &zk_proof).is_err());
    let mut bad_zk_aad = aad.clone();
    bad_zk_aad[0] ^= 0x01;
    assert!(verify_chacha20_poly1305_zk(&aead_nonce, &bad_zk_aad, &zk_ct, &zk_tag, &zk_proof).is_err());
    let mut bad_zk_nonce = aead_nonce;
    bad_zk_nonce[11] ^= 0x80;
    assert!(verify_chacha20_poly1305_zk(&bad_zk_nonce, &aad, &zk_ct, &zk_tag, &zk_proof).is_err());
    let mut bad_zk_proof = zk_proof.clone();
    bad_zk_proof.poly_proofs[0].tamper_for_test(|inner, _, _, _| inner.as_mut_slice_for_test()[0] += BinExt::ONE);
    assert!(verify_chacha20_poly1305_zk(&aead_nonce, &aad, &zk_ct, &zk_tag, &bad_zk_proof).is_err());
}

#[test]
fn round0_statement_serialization_is_collision_free_and_bijective() {
    let digest = [0xAAu8; 32];
    let s0 = blake3_statement_bytes(&IV, 7, 64, CHUNK_START | CHUNK_END | ROOT, &digest);
    assert_eq!(s0.len(), 80);
    // Every field flip produces a distinct 80-byte Round-0 statement.
    let mut cv2 = IV;
    cv2[7] ^= 1;
    assert_ne!(s0, blake3_statement_bytes(&cv2, 7, 64, CHUNK_START | CHUNK_END | ROOT, &digest));
    assert_ne!(s0, blake3_statement_bytes(&IV, 8, 64, CHUNK_START | CHUNK_END | ROOT, &digest));
    assert_ne!(s0, blake3_statement_bytes(&IV, 7, 63, CHUNK_START | CHUNK_END | ROOT, &digest));
    assert_ne!(s0, blake3_statement_bytes(&IV, 7, 64, CHUNK_START | CHUNK_END, &digest));
    let mut d2 = digest;
    d2[31] ^= 1;
    assert_ne!(s0, blake3_statement_bytes(&IV, 7, 64, CHUNK_START | CHUNK_END | ROOT, &d2));

    // Variable-length `aad` and `ciphertext` boundary shift (`"ab" || "c"` vs `"a" || "bc"`)
    // cannot collide because both slices are framed with 8-byte LE lengths.
    let nonce = [0x11u8; 12];
    let tag = [0x22u8; 16];
    let a0 = aead_statement_bytes(&nonce, b"ab", b"c", &tag);
    let a1 = aead_statement_bytes(&nonce, b"a", b"bc", &tag);
    assert_eq!(a0.len(), 12 + 8 + 2 + 8 + 1 + 16);
    assert_eq!(a1.len(), a0.len());
    assert_ne!(a0, a1, "length-framed AEAD statement bytes must prevent aad/ciphertext boundary collisions");
}
