//! Official BLAKE3 test vectors, transparent (`XorAndCo`) and hiding (`run_hidden` + `ZKU1`)
//! `dsig-slab` proofs, and changed statements and proofs that are refused.

use dsig_binfield::{BinExt, BinTarget};
use dsig_field::rng::XofRng;
use panzk_xorand::blake3::{
    BLAKE3_INPUT_BITS, BLAKE3_OUTPUT_BITS, CHUNK_END, CHUNK_LEN, CHUNK_START, IV, KEYED_HASH,
    PARENT, ROOT, blake3_compress, blake3_derive_key, blake3_hash, blake3_hash_trace,
    blake3_inputs, blake3_keyed_hash, blake3_output_words, blake3_statement_bytes, compress_words,
    prove_blake3_compress, prove_blake3_compress_zk, verify_blake3_compress,
    verify_blake3_compress_zk, words_from_le_block, xof_output,
};
use panzk_xorand::{Circuit, Lin};

fn hex_of(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn paint_blake3_test_input(len: usize) -> Vec<u8> {
    (0..len).map(|i| (i % 251) as u8).collect()
}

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
}
