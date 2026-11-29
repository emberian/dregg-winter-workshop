//! `aes128_gcm_circuit`: HVZK proofs of AES-128-GCM tags against the Lean-emitted descriptors.

use std::time::Instant;

use dsig_field::rng::XofRng;
use dsig_realcrypto::aes128_gcm::Aes128;
use dsig_realcrypto::aes128_gcm_circuit::*;
use dsig_realcrypto::hex;

struct Kat {
    key: [u8; 16],
    iv: [u8; 12],
    aad: Vec<u8>,
    ct: Vec<u8>,
    tag: [u8; 16],
}

fn kat(key: &str, iv: &str, aad: &str, ct: &str, tag: &str) -> Kat {
    let field = |s: &str| if s == "-" { Vec::new() } else { hex(s) };
    Kat {
        key: field(key).try_into().expect("key"),
        iv: field(iv).try_into().expect("iv"),
        aad: field(aad),
        ct: field(ct),
        tag: field(tag).try_into().expect("tag"),
    }
}

/// Fields `key nonce aad pt ct tag` of the vector file.
fn file_kats() -> Vec<Kat> {
    include_str!("kat/aes128_gcm.kat.txt")
        .lines()
        .filter(|l| !l.starts_with('#') && !l.trim().is_empty())
        .map(|l| {
            let f: Vec<&str> = l.split_whitespace().collect();
            kat(f[0], f[1], f[2], f[4], f[5])
        })
        .collect()
}

/// GCM specification test case 2: no AAD, one ciphertext block, `m = 2`.
fn case2() -> Kat {
    kat(
        "00000000000000000000000000000000",
        "000000000000000000000000",
        "-",
        "0388dace60b6a392f328c2b971b2fe78",
        "ab6e47d42cec13bdf53a67b21257bddf",
    )
}

/// GCM specification test case 4: 20 bytes of AAD, 60 bytes of ciphertext, `m = 7`.
fn case4() -> Kat {
    kat(
        "feffe9928665731c6d6a8f9467308308",
        "cafebabefacedbaddecaf888",
        "feedfacedeadbeeffeedfacedeadbeefabaddad2",
        "42831ec2217774244b7221b784d0d49ce3aa212f2c02a4e035c17e2329aca12e\
         21d514b25466931c7d8f6a5aac84aa051ba30b396a0aac973d58e091",
        "5bc94fbc3221a5db94fae95ae7121a47",
    )
}

/// Prove with the key, verify against the vector's tag, and print sizes and wall-clock times
/// (single runs on whatever machine runs the tests: not a benchmark).
fn prove_and_verify(label: &str, k: &Kat, seed: u8) {
    let mut rng = XofRng::from_seed([seed; 32]);
    let c = Aes128GcmCircuit::for_message(&k.aad, &k.ct).expect("pinned shape");
    let t0 = Instant::now();
    let (proof, tag) = prove(&k.key, &k.iv, &k.aad, &k.ct, &mut rng).expect("pinned shape");
    let t_prove = t0.elapsed();
    assert_eq!(tag, k.tag, "the trace computes the vector's tag");
    let t1 = Instant::now();
    verify(&k.iv, &k.aad, &k.ct, &k.tag, &proof).expect("honest proof verifies");
    let t_verify = t1.elapsed();
    println!(
        "aes128_gcm {label}: m = {}, proof {} bytes, prove {:?}, verify {:?}, rows {:?}",
        c.blocks(),
        proof.to_bytes().len(),
        t_prove,
        t_verify,
        c.table_rows()
    );
}

#[test]
fn trace_agrees_with_the_reference_cipher() {
    let k = case4();
    let c = Aes128GcmCircuit::for_message(&k.aad, &k.ct).expect("m = 7");
    let tr = c.trace(&k.key, &k.iv, &k.aad, &k.ct).expect("m = 7");
    let aes = Aes128::new(&k.key);
    let mut j0 = [0u8; 16];
    j0[..12].copy_from_slice(&k.iv);
    j0[15] = 1;
    assert_eq!(tr.aes[LAST_ROUND].h.o, aes.encrypt_block(&[0; 16]));
    assert_eq!(tr.aes[LAST_ROUND].j.o, aes.encrypt_block(&j0));
    assert_eq!(tr.tag, k.tag);
    assert_eq!(tr.x.len(), 16 * 7);
}

#[test]
fn honest_gcm_test_case_2_verifies() {
    prove_and_verify("GCM test case 2", &case2(), 1);
}

#[test]
fn honest_gcm_test_case_4_verifies() {
    prove_and_verify("GCM test case 4", &case4(), 2);
}

#[test]
fn honest_kat_file_vector_verifies() {
    // The third vector of the file: 20 bytes of AAD and 60 bytes of ciphertext, `m = 7`.
    let ks = file_kats();
    assert_eq!(ks.len(), 7);
    assert_eq!(ghash_blocks(&ks[2].aad, &ks[2].ct), 7);
    prove_and_verify("KAT file vector 3", &ks[2], 3);
}

#[test]
fn block_counts_without_a_pinned_shape_are_refused() {
    // The fifth vector of the file has 13 bytes of AAD and one ciphertext byte: `m = 3`.
    let k = &file_kats()[4];
    assert_eq!(ghash_blocks(&k.aad, &k.ct), 3);
    let mut rng = XofRng::from_seed([4; 32]);
    assert_eq!(prove(&k.key, &k.iv, &k.aad, &k.ct, &mut rng).err(), Some(Aes128GcmError::UnsupportedBlocks(3)));
    let two = Aes128GcmCircuit::for_blocks(2).expect("m = 2");
    assert_eq!(two.trace(&k.key, &k.iv, &k.aad, &k.ct).err(), Some(Aes128GcmError::BlockCount { circuit: 2, message: 3 }));
}
