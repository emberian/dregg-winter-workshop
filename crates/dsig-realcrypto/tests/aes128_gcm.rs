//! SP 800-38D AES-128-GCM against cross-implementation vectors, and forgery falsifiers.

use dsig_realcrypto::aes128_gcm::{Aes128Gcm, gf128_mul};
use dsig_realcrypto::hex;

struct Kat {
    key: [u8; 16],
    iv: [u8; 12],
    aad: Vec<u8>,
    pt: Vec<u8>,
    ct: Vec<u8>,
    tag: [u8; 16],
}

fn field(s: &str) -> Vec<u8> {
    if s == "-" { Vec::new() } else { hex(s) }
}

fn kats() -> Vec<Kat> {
    include_str!("kat/aes128_gcm.kat.txt")
        .lines()
        .filter(|l| !l.starts_with('#') && !l.trim().is_empty())
        .map(|l| {
            let f: Vec<&str> = l.split_whitespace().collect();
            Kat {
                key: field(f[0]).try_into().expect("key"),
                iv: field(f[1]).try_into().expect("iv"),
                aad: field(f[2]),
                pt: field(f[3]),
                ct: field(f[4]),
                tag: field(f[5]).try_into().expect("tag"),
            }
        })
        .collect()
}

#[test]
fn gcm_kats_seal_and_open() {
    let ks = kats();
    assert_eq!(ks.len(), 7);
    for k in &ks {
        let g = Aes128Gcm::new(&k.key);
        let (ct, tag) = g.seal(&k.iv, &k.aad, &k.pt);
        assert_eq!(ct, k.ct);
        assert_eq!(tag, k.tag);
        assert_eq!(g.open(&k.iv, &k.aad, &k.ct, &k.tag).as_deref(), Some(k.pt.as_slice()));
    }
}

#[test]
fn gf128_mul_is_a_commutative_field_product() {
    let one = 1u128 << 127;
    let (a, b, c) = (0x66e94bd4ef8a2c3b884cfa59ca342b2e_u128, 0x0388dace60b6a392f328c2b971b2fe78_u128, 0x1234_u128);
    assert_eq!(gf128_mul(a, one), a);
    assert_eq!(gf128_mul(a, b), gf128_mul(b, a));
    assert_eq!(gf128_mul(a, b ^ c), gf128_mul(a, b) ^ gf128_mul(a, c));
}

#[test]
fn regression_tampered_ciphertext_aad_tag_iv_key_rejected() {
    for k in kats() {
        let g = Aes128Gcm::new(&k.key);
        if !k.ct.is_empty() {
            let mut ct = k.ct.clone();
            let mid = ct.len() / 2;
            ct[mid] ^= 0x01;
            assert!(g.open(&k.iv, &k.aad, &ct, &k.tag).is_none(), "ct bit flip");
            assert!(g.open(&k.iv, &k.aad, &k.ct[..k.ct.len() - 1], &k.tag).is_none(), "truncated ct");
        }
        let mut aad = k.aad.clone();
        aad.push(0);
        assert!(g.open(&k.iv, &aad, &k.ct, &k.tag).is_none(), "aad extension");
        for byte in [0, 15] {
            let mut tag = k.tag;
            tag[byte] ^= 0x80;
            assert!(g.open(&k.iv, &k.aad, &k.ct, &tag).is_none(), "tag bit flip");
        }
        let mut iv = k.iv;
        iv[11] ^= 1;
        assert!(g.open(&iv, &k.aad, &k.ct, &k.tag).is_none(), "iv flip");
        let mut key = k.key;
        key[0] ^= 1;
        assert!(Aes128Gcm::new(&key).open(&k.iv, &k.aad, &k.ct, &k.tag).is_none(), "key flip");
    }
}

#[test]
fn regression_aad_ciphertext_boundary_shift_rejected() {
    // GHASH binds len(A) and len(C): moving bytes across the AAD/CT boundary must not verify.
    let g = Aes128Gcm::new(&[9; 16]);
    let (ct, tag) = g.seal(&[3; 12], &[0u8; 16], &[0u8; 16]);
    let mut aad = vec![0u8; 16];
    aad.extend_from_slice(&ct);
    assert!(g.open(&[3; 12], &aad, &[], &tag).is_none());
}
