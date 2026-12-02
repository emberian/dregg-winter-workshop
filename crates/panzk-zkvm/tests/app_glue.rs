//! Positive and negative falsifier tests for ergonomic Pancake app-glue (`pub`/`sec`, angelic
//! `@witness`, typed coprocessor FFI `@sha256`/`@blake3`/`@chacha20_poly1305`/`@dfa`, and
//! zero-copy dCBOR/COSE & JWT slice decoders).

use std::sync::Arc;

use panzk_voleith::Params;
use panzk_xorand::Circuit;
use panzk_xorand::blake3::blake3_hash;
use panzk_xorand::chacha20::chacha20_poly1305_encrypt;
use panzk_zkvm::app_glue::{
    ChaCha20Poly1305Glue, CoprocKind, CoseKeyCommitmentGlue, GlueBuilder, GlueExp, GluePublicInputs,
    GlueWitness, HashCoproc, JwtClaimsSliceGlue, blake3_msg_wire_offset, chacha20_pt_wire_offset,
    encode_es256_cose_key, sha256_msg_wire_offset,
};

#[test]
fn lean_checked_wire_offsets_stay_in_block_bounds() {
    for d in 0..128 {
        for j in 0..8 {
            assert!(sha256_msg_wire_offset(d, j) >= 256 && sha256_msg_wire_offset(d, j) < 768);
            assert!(blake3_msg_wire_offset(d, j) >= 256 && blake3_msg_wire_offset(d, j) < 768);
            assert!(chacha20_pt_wire_offset(d, j) >= 384 && chacha20_pt_wire_offset(d, j) < 896);
        }
    }
}

#[test]
fn guarded_angelic_witness_accepts_valid_and_rejects_violated_guard() {
    // Prove knowledge of an angelic `@witness x` such that `(x + 17) == pub_target` and `x < 100`.
    let mut b = GlueBuilder::new();
    let pub_target = b.pub_var("target");
    let w_x = b.witness_var("x", |w| {
        GlueExp::xor(GlueExp::lt(GlueExp::var(w), GlueExp::konst(100)), GlueExp::konst(1))
    });
    b.assert_eq(GlueExp::add(GlueExp::var(w_x), GlueExp::konst(17)), GlueExp::var(pub_target));
    let compiled = b.build().compile().unwrap();

    let params = Params::qrom_s();
    let mut pub_in = GluePublicInputs::default();
    pub_in.vars.insert(pub_target, 59); // 42 + 17 = 59
    let mut wit = GlueWitness::default();
    wit.vars.insert(w_x, 42);

    assert!(compiled.check_witness(&pub_in, &wit).unwrap());
    let proof = compiled.prove(&params, &pub_in, &wit, [1; 32]).unwrap();
    assert_eq!(compiled.verify(&params, &pub_in, &proof), Ok(()));

    // Negative falsifier 1: wrong public target rejects verification.
    let mut bad_pub = pub_in.clone();
    bad_pub.vars.insert(pub_target, 60);
    assert!(compiled.verify(&params, &bad_pub, &proof).is_err());

    // Negative falsifier 2: out-of-range angelic witness (`x = 100`, `target = 117`) violates guard.
    let mut pub_oob = GluePublicInputs::default();
    pub_oob.vars.insert(pub_target, 117);
    let mut wit_oob = GlueWitness::default();
    wit_oob.vars.insert(w_x, 100);
    assert!(!compiled.check_witness(&pub_oob, &wit_oob).unwrap());
    assert!(compiled.prove(&params, &pub_oob, &wit_oob, [2; 32]).is_err());
}

#[test]
fn cose_key_zero_copy_glue_proves_and_rejects_tampered_alg_or_commit() {
    let params = Params::qrom_s();
    let qx = [0x11u8; 32];
    let qy = [0x22u8; 32];
    let cose_key = encode_es256_cose_key(&qx, &qy);
    let blind = [0x5Au8; 32];
    let mut preimage = Vec::with_capacity(109);
    preimage.extend_from_slice(&cose_key);
    preimage.extend_from_slice(&blind);

    for hash in [HashCoproc::Blake3, HashCoproc::Sha256] {
        let commit = hash.hash_bytes(&preimage);
        let glue = CoseKeyCommitmentGlue::build(hash).unwrap();
        let (pub_in, wit) = glue.inputs_and_witness(&cose_key, &blind, &commit);

        assert!(glue.compiled.check_witness(&pub_in, &wit).unwrap());
        let proof = glue.compiled.prove(&params, &pub_in, &wit, [0x33; 32]).unwrap();
        assert_eq!(glue.compiled.verify(&params, &pub_in, &proof), Ok(()));

        // Negative falsifier 1: tampered commitment in public statement is rejected.
        let mut wrong_commit = commit;
        wrong_commit[0] ^= 1;
        let (bad_pub, _) = glue.inputs_and_witness(&cose_key, &blind, &wrong_commit);
        assert!(glue.compiled.verify(&params, &bad_pub, &proof).is_err());

        // Negative falsifier 2: tampering COSE alg byte (`0x26` ES256 -> `0x39` RS256) is rejected
        // even when the commitment matches the tampered COSE bytes!
        let mut tampered_cose = cose_key;
        tampered_cose[4] = 0x39;
        let mut tampered_pre = Vec::with_capacity(109);
        tampered_pre.extend_from_slice(&tampered_cose);
        tampered_pre.extend_from_slice(&blind);
        let tampered_commit = hash.hash_bytes(&tampered_pre);
        let (t_pub, t_wit) = glue.inputs_and_witness(&tampered_cose, &blind, &tampered_commit);
        assert!(!glue.compiled.check_witness(&t_pub, &t_wit).unwrap());
        assert!(glue.compiled.prove(&params, &t_pub, &t_wit, [0x34; 32]).is_err());
    }
}

#[test]
fn jwt_claims_zero_copy_glue_proves_and_rejects_bad_offset_or_claim() {
    let params = Params::qrom_s();
    let mut payload = [b' '; 128];
    let json = b"{\"iss\":\"https://id.example\",\"sub\":\"alice\",\"role\":\"admin\",\"exp\":1900000000}";
    payload[..json.len()].copy_from_slice(json);
    // Put a 16-byte (2-word) claim slice at secret word offset 5 (byte 40..56).
    let claim = b",\"role\":\"admin\",";
    payload[40..56].copy_from_slice(claim);
    let digest = HashCoproc::Blake3.hash_bytes(&payload);

    let jwt = JwtClaimsSliceGlue::build(16, 2, HashCoproc::Blake3).unwrap();
    let (pub_in, wit) = jwt.inputs_and_witness(&payload, claim, 5, &digest).unwrap();

    assert!(jwt.compiled.check_witness(&pub_in, &wit).unwrap());
    let proof = jwt.compiled.prove(&params, &pub_in, &wit, [0x77; 32]).unwrap();
    assert_eq!(jwt.compiled.verify(&params, &pub_in, &proof), Ok(()));

    // Negative falsifier 1: out-of-range `@witness` offset (`w_idx = 15 >= 16 - 2 + 1`) rejected.
    let (oob_pub, oob_wit) = jwt.inputs_and_witness(&payload, claim, 15, &digest).unwrap();
    assert!(!jwt.compiled.check_witness(&oob_pub, &oob_wit).unwrap());
    assert!(jwt.compiled.prove(&params, &oob_pub, &oob_wit, [0x78; 32]).is_err());

    // Negative falsifier 2: wrong angelic offset (`w_idx = 4`) rejected.
    let (off_pub, off_wit) = jwt.inputs_and_witness(&payload, claim, 4, &digest).unwrap();
    assert!(!jwt.compiled.check_witness(&off_pub, &off_wit).unwrap());

    // Negative falsifier 3: forged public claim (`"guest"` instead of `"admin"`) rejected.
    let forged_claim = b",\"role\":\"guest\",";
    let (forged_pub, _) = jwt.inputs_and_witness(&payload, forged_claim, 5, &digest).unwrap();
    assert!(jwt.compiled.verify(&params, &forged_pub, &proof).is_err());

    // Negative falsifier 4: tampered digest rejected.
    let mut bad_digest = digest;
    bad_digest[31] ^= 0x80;
    let (bad_dig_pub, _) = jwt.inputs_and_witness(&payload, claim, 5, &bad_digest).unwrap();
    assert!(jwt.compiled.verify(&params, &bad_dig_pub, &proof).is_err());
}

#[test]
fn chacha20_poly1305_and_dfa_one_line_ffi_roundtrip_and_falsifiers() {
    // 1. 1-line `@chacha20_poly1305` FFI under `faest_128f` (fast check in unit test; `qrom_s` in example).
    let key = [0x24u8; 32];
    let nonce = *b"0123456789ab";
    let aad = b"associated-data!"; // 16 bytes
    let pt = b"PANZK001hello-world-secret-body!"; // 32 bytes
    let (ct, tag) = chacha20_poly1305_encrypt(&key, &nonce, aad, pt);

    let aead = ChaCha20Poly1305Glue::build(aad.len(), pt.len()).unwrap();
    let (pub_in, wit) = aead.inputs_and_witness(&key, &nonce, aad, pt, &ct, &tag).unwrap();
    let params = Params::faest_128f();
    assert!(aead.compiled.check_witness(&pub_in, &wit).unwrap());
    let proof = aead.compiled.prove(&params, &pub_in, &wit, [0x55; 32]).unwrap();
    assert_eq!(aead.compiled.verify(&params, &pub_in, &proof), Ok(()));

    // Negative falsifier: flipped Poly1305 tag bit rejected.
    let mut bad_tag = tag;
    bad_tag[15] ^= 1;
    let (bad_pub, _) = aead.inputs_and_witness(&key, &nonce, aad, pt, &ct, &bad_tag).unwrap();
    assert!(aead.compiled.verify(&params, &bad_pub, &proof).is_err());

    // 2. 1-line `@dfa` FFI checking that an 8-byte secret slice starts with ASCII `'{'` (`0x7B`)
    //    via a minimal XOR-AND automaton circuit (`outputs[0] = 1` iff byte 0 == 0x7B).
    //    Byte 0 = 0x7B = 0b0111_1011 -> bits: b0=1, b1=1, b2=0, b3=1, b4=1, b5=1, b6=1, b7=0.
    let dfa_text = "xorand inputs 64 rows 7 outputs 1
64 | 0 0 | 0 1 | 0
65 | 1 2 | 0 3 | 0
66 | 0 4 | 0 5 | 0
67 | 0 6 | 1 7 | 0
68 | 0 64 | 0 65 | 0
69 | 0 66 | 0 67 | 0
70 | 0 68 | 0 69 | 0
0 70";
    let dfa_circ = Arc::new(Circuit::parse(dfa_text).unwrap());
    let mut b = GlueBuilder::new();
    let msg_slice = b.sec_slice("msg", 1);
    let dfa_out = b.sec_slice("dfa_ok", 1);
    b.ffi(CoprocKind::Dfa { len: 8, pad: 0, circuit: dfa_circ }, msg_slice, dfa_out);
    let acc = b.load_word(dfa_out, 0, "acc");
    b.assert_eq(GlueExp::var(acc), GlueExp::konst(1));
    let compiled_dfa = b.build().compile().unwrap();

    let pub_dfa = GluePublicInputs::default();
    let mut ok_wit = GlueWitness::default();
    ok_wit.slices.insert(msg_slice, vec![u64::from_le_bytes(*b"{\"k\":1}\n")]);
    assert!(compiled_dfa.check_witness(&pub_dfa, &ok_wit).unwrap());
    let dfa_proof = compiled_dfa.prove(&Params::qrom_s(), &pub_dfa, &ok_wit, [0x66; 32]).unwrap();
    assert_eq!(compiled_dfa.verify(&Params::qrom_s(), &pub_dfa, &dfa_proof), Ok(()));

    let mut bad_wit = GlueWitness::default();
    bad_wit.slices.insert(msg_slice, vec![u64::from_le_bytes(*b"[\"k\":1]\n")]);
    assert!(!compiled_dfa.check_witness(&pub_dfa, &bad_wit).unwrap());
}

#[test]
fn rejects_mutated_aad_padding_bytes() {
    // 5-byte TLS 1.3 AAD (`aad_bytes % 8 == 5 != 0`): trailing 3 bytes of `aad_vars[0]` and
    // `aead_in_slice[6]` must be strictly zero-constrained.
    let key = [0x42u8; 32];
    let nonce = *b"tls13nonce00";
    let aad = [0x17, 0x03, 0x03, 0x00, 0x18]; // 5 bytes
    let pt = *b"12345678"; // 8 bytes
    let (ct, tag) = chacha20_poly1305_encrypt(&key, &nonce, &aad, &pt);

    let aead = ChaCha20Poly1305Glue::build(aad.len(), pt.len()).unwrap();
    let (pub_in, wit) = aead.inputs_and_witness(&key, &nonce, &aad, &pt, &ct, &tag).unwrap();
    let params = Params::faest_128f();
    assert!(aead.compiled.check_witness(&pub_in, &wit).unwrap());
    let proof = aead.compiled.prove(&params, &pub_in, &wit, [0x91; 32]).unwrap();
    assert_eq!(aead.compiled.verify(&params, &pub_in, &proof), Ok(()));

    // Mutate only trailing padding byte 7 (`bit 56`) of BOTH `aad_vars[0]` and `aead_in_slice[6]`:
    // without F-2a this would forge a valid proof for non-canonical `pub_inputs`!
    let mut forged_pub = pub_in.clone();
    *forged_pub.vars.get_mut(&aead.aad_vars[0]).unwrap() |= 0xAAu64 << 56;
    assert!(aead.compiled.verify(&params, &forged_pub, &proof).is_err());

    let mut forged_wit = wit.clone();
    forged_wit.slices.get_mut(&aead.aead_in_slice).unwrap()[6] |= 0xAAu64 << 56;
    assert!(!aead.compiled.check_witness(&forged_pub, &forged_wit).unwrap());
    assert!(aead.compiled.prove(&params, &forged_pub, &forged_wit, [0x92; 32]).is_err());
}

#[test]
fn rejects_nonzero_high_nonce_bits() {
    let key = [0x19u8; 32];
    let nonce = *b"nonce_96bits";
    let aad = *b"01234567"; // 8 bytes
    let pt = *b"abcdefgh"; // 8 bytes
    let (ct, tag) = chacha20_poly1305_encrypt(&key, &nonce, &aad, &pt);

    let aead = ChaCha20Poly1305Glue::build(aad.len(), pt.len()).unwrap();
    let (pub_in, wit) = aead.inputs_and_witness(&key, &nonce, &aad, &pt, &ct, &tag).unwrap();
    let params = Params::faest_128f();
    let proof = aead.compiled.prove(&params, &pub_in, &wit, [0x93; 32]).unwrap();
    assert_eq!(aead.compiled.verify(&params, &pub_in, &proof), Ok(()));

    // 1. Mutating upper 32 bits of `nonce_vars[1]` on a valid proof must fail verification.
    let mut bad_pub = pub_in.clone();
    *bad_pub.vars.get_mut(&aead.nonce_vars[1]).unwrap() |= 1u64 << 32;
    assert!(aead.compiled.verify(&params, &bad_pub, &proof).is_err());

    // 2. Setting upper 32 bits of BOTH `nonce_vars[1]` and `aead_in_slice[5]` must fail witness check.
    let mut bad_wit = wit.clone();
    bad_wit.slices.get_mut(&aead.aead_in_slice).unwrap()[5] |= 1u64 << 32;
    assert!(!aead.compiled.check_witness(&bad_pub, &bad_wit).unwrap());
    assert!(aead.compiled.prove(&params, &bad_pub, &bad_wit, [0x94; 32]).is_err());
}

#[test]
fn preserves_sec_var_read_before_reassign() {
    // `s` is a secret input read FIRST (`pub_initial_plus_5 == s + 5`), then reassigned
    // (`s = s + 10`), then read again (`pub_updated == s`). Also verifies that assigning to a
    // `Qual::Pub` variable constrains rather than silently overwriting it!
    let mut b = GlueBuilder::new();
    let pub_init = b.pub_var("pub_init");
    let pub_updated = b.pub_var("pub_updated");
    let s = b.sec_var("s");

    b.assert_eq(GlueExp::add(GlueExp::var(s), GlueExp::konst(5)), GlueExp::var(pub_init));
    b.assign(s, GlueExp::add(GlueExp::var(s), GlueExp::konst(10)));
    b.assign(pub_updated, GlueExp::var(s));
    let compiled = b.build().compile().unwrap();
    assert!(compiled.var_input_base(s).is_some(), "sec var read before write must get input wires");

    let params = Params::faest_128f();
    let mut pub_in = GluePublicInputs::default();
    pub_in.vars.insert(pub_init, 105); // 100 + 5
    pub_in.vars.insert(pub_updated, 110); // 100 + 10
    let mut wit = GlueWitness::default();
    wit.vars.insert(s, 100);

    assert!(compiled.check_witness(&pub_in, &wit).unwrap());
    let proof = compiled.prove(&params, &pub_in, &wit, [0x95; 32]).unwrap();
    assert_eq!(compiled.verify(&params, &pub_in, &proof), Ok(()));

    // Wrong `pub_init` (`0 + 5 = 5` if `s` had been zero-initialized) is rejected!
    let mut zero_init_pub = GluePublicInputs::default();
    zero_init_pub.vars.insert(pub_init, 5);
    zero_init_pub.vars.insert(pub_updated, 10);
    assert!(!compiled.check_witness(&zero_init_pub, &wit).unwrap());

    // Wrong `pub_updated` (if `b.assign(pub_updated, ...)` had silently overwritten `pub_updated`!) is rejected!
    let mut forged_pub = pub_in.clone();
    forged_pub.vars.insert(pub_updated, 999);
    assert!(!compiled.check_witness(&forged_pub, &wit).unwrap());
    assert!(compiled.verify(&params, &forged_pub, &proof).is_err());
}

#[test]
fn propagates_store_into_ffi_witness() {
    // Compute secret words via `Assign` + `Store` into a `sec_slice` and feed directly into `@blake3`!
    let mut b = GlueBuilder::new();
    let expected_dig: [_; 4] = core::array::from_fn(|i| b.pub_var(format!("dig_{i}")));
    let secret_seed = b.sec_var("seed");
    let scratch_in = b.sec_slice("scratch_in", 2); // 16 bytes
    let digest_out = b.sec_slice("digest_out", 4);

    b.store_word(scratch_in, 0, GlueExp::add(GlueExp::var(secret_seed), GlueExp::konst(0x1111_2222_3333_4444)));
    b.store_word(scratch_in, 1, GlueExp::xor(GlueExp::var(secret_seed), GlueExp::konst(0xAAAA_BBBB_CCCC_DDDD)));
    b.ffi(CoprocKind::Blake3 { in_bytes: 16 }, scratch_in, digest_out);
    for (i, &dv) in expected_dig.iter().enumerate() {
        let w = b.load_word(digest_out, i, format!("out_{i}"));
        b.assert_eq(GlueExp::var(w), GlueExp::var(dv));
    }
    let compiled = b.build().compile().unwrap();
    assert!(compiled.slice_input_base(scratch_in).is_none(), "fully Store-populated slice needs zero input wires");

    let seed_val = 0x0102_0304_0506_0708u64;
    let w0 = seed_val.wrapping_add(0x1111_2222_3333_4444);
    let w1 = seed_val ^ 0xAAAA_BBBB_CCCC_DDDD;
    let mut msg = [0u8; 16];
    msg[0..8].copy_from_slice(&w0.to_le_bytes());
    msg[8..16].copy_from_slice(&w1.to_le_bytes());
    let dig = blake3_hash(&msg);

    let mut pub_in = GluePublicInputs::default();
    for (i, &dv) in expected_dig.iter().enumerate() {
        pub_in.vars.insert(dv, u64::from_le_bytes(dig[8 * i..8 * i + 8].try_into().unwrap()));
    }
    let mut wit = GlueWitness::default();
    wit.vars.insert(secret_seed, seed_val);

    let params = Params::faest_128f();
    assert!(compiled.check_witness(&pub_in, &wit).unwrap());
    let proof = compiled.prove(&params, &pub_in, &wit, [0x96; 32]).unwrap();
    assert_eq!(compiled.verify(&params, &pub_in, &proof), Ok(()));
}

#[test]
fn rejects_out_of_bounds_mux_index() {
    // Use an unguarded `sec_var` as `idx_var` in `mux_select` (3 candidates, `count = 3`):
    // `idx_var >= 3` must NEVER silently evaluate to `0`!
    let mut b = GlueBuilder::new();
    let pub_out = b.pub_var("out");
    let idx = b.sec_var("idx");
    let c0 = b.sec_var("c0");
    let c1 = b.sec_var("c1");
    let c2 = b.sec_var("c2");
    let sel = b.mux_select(idx, vec![c0, c1, c2], "sel");
    b.assert_eq(GlueExp::var(sel), GlueExp::var(pub_out));
    let compiled = b.build().compile().unwrap();

    let params = Params::faest_128f();
    let mut wit = GlueWitness::default();
    wit.vars.insert(c0, 11);
    wit.vars.insert(c1, 22);
    wit.vars.insert(c2, 33);
    wit.vars.insert(idx, 2);
    let mut pub_ok = GluePublicInputs::default();
    pub_ok.vars.insert(pub_out, 33);
    assert!(compiled.check_witness(&pub_ok, &wit).unwrap());
    let proof = compiled.prove(&params, &pub_ok, &wit, [0x97; 32]).unwrap();
    assert_eq!(compiled.verify(&params, &pub_ok, &proof), Ok(()));

    // Out-of-bounds `idx = 3` claiming `out = 0` must be strictly rejected!
    let mut oob_wit = wit.clone();
    oob_wit.vars.insert(idx, 3);
    let mut pub_zero = GluePublicInputs::default();
    pub_zero.vars.insert(pub_out, 0);
    assert!(!compiled.check_witness(&pub_zero, &oob_wit).unwrap());
    assert!(compiled.prove(&params, &pub_zero, &oob_wit, [0x98; 32]).is_err());
}
