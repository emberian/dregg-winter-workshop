//! Native tests against blst and a Sepolia sync-committee aggregate.

use std::vec::Vec;

use sha2::{Digest, Sha256};

use crate::fp::{Fp, Fp2};
use crate::h2c::{
    add_with_slope, curve_g, hash_to_field, iso_affine, iso_parts, slope, sswu_denominator,
    sswu_x1, B_OVER_Z_A, MINUS_B_OVER_A, SSWU_A, SSWU_B, SSWU_Z,
};
use crate::*;

/// blst's RFC 9380 hash_to_G2 of `msg` with [`DST`], as an affine big-endian encoding.
fn blst_hash(msg: &[u8]) -> G2 {
    let mut p = blst::blst_p2::default();
    let mut a = blst::blst_p2_affine::default();
    let mut out = [0u8; 192];
    // SAFETY: blst reads the message and tag and writes the fixed-size outputs.
    unsafe {
        blst::blst_hash_to_g2(
            &mut p,
            msg.as_ptr(),
            msg.len(),
            DST.as_ptr(),
            DST.len(),
            core::ptr::null(),
            0,
        );
        blst::blst_p2_to_affine(&mut a, &p);
        blst::blst_p2_affine_serialize(out.as_mut_ptr(), &a);
    }
    out
}

/// 64 messages: all-zero, all-one bits, single set bytes at the ends, a counter, and
/// SHA-256 outputs.
fn messages() -> Vec<[u8; 32]> {
    let mut out = Vec::new();
    out.push([0u8; 32]);
    out.push([0xff; 32]);
    let mut m = [0u8; 32];
    m[0] = 1;
    out.push(m);
    let mut m = [0u8; 32];
    m[31] = 1;
    out.push(m);
    out.push(core::array::from_fn(|i| i as u8));
    out.push(core::array::from_fn(|i| 0x80 | i as u8));
    let mut i = 0u32;
    while out.len() < 64 {
        out.push(Sha256::digest(i.to_le_bytes()).into());
        i += 1;
    }
    out
}

#[test]
fn hash_to_g2_matches_blst_for_64_messages() {
    for m in messages() {
        let h = hints(&m);
        assert_eq!(hash_to_g2(&m, &h), Some(blst_hash(&m)), "message {}", hex::encode(m));
    }
}

#[test]
fn every_single_bit_change_of_the_hints_is_refused() {
    // Each hint is the unique canonical value passing its check, so a change of any
    // one bit makes hash_to_g2 return None (never a different point).
    for m in &messages()[..3] {
        let h = hints(m);
        for byte in 0..HINT_BYTES {
            for bit in 0..8 {
                let mut changed = h;
                changed[byte] ^= 1 << bit;
                assert_eq!(hash_to_g2(m, &changed), None, "byte {byte} bit {bit}");
            }
        }
    }
}

#[test]
fn negated_y_hint_is_refused() {
    // The other square root differs from the hint in many bytes; the sign rule refuses it.
    let m = [7u8; 32];
    let mut h = hints(&m);
    for i in 0..2 {
        let y = Fp2::from_be(&h[96 * i..96 * (i + 1)]).unwrap();
        let mut c = h;
        y.neg().to_be(&mut c[96 * i..96 * (i + 1)]);
        assert_eq!(hash_to_g2(&m, &c), None);
    }
    h[0] = 0xff;
    assert_eq!(hash_to_g2(&m, &h), None, "a non-canonical field element is refused");
}

#[test]
fn field_constants_are_what_they_claim() {
    // -p^{-1} mod 2^32, checked through Montgomery multiplication: 1 * R / R = 1.
    assert_eq!(Fp::ONE.mul(&Fp::ONE), Fp::ONE);
    let two = Fp::ONE.double();
    let mut b = [0u8; 48];
    two.to_be(&mut b);
    assert_eq!(b[47], 2);
    assert!(b[..47].iter().all(|&x| x == 0));
    assert_eq!(Fp::from_be(&b), Some(two));

    // A = 240 u, B = 1012 (1 + u), Z = -(2 + u).
    let small = |n: u32| {
        let mut b = [0u8; 48];
        b[44..].copy_from_slice(&n.to_be_bytes());
        Fp::from_be(&b).unwrap()
    };
    assert_eq!(SSWU_A, Fp2 { c0: Fp::ZERO, c1: small(240) });
    assert_eq!(SSWU_B, Fp2 { c0: small(1012), c1: small(1012) });
    assert_eq!(SSWU_Z, Fp2 { c0: small(2).neg(), c1: small(1).neg() });
    assert_eq!(MINUS_B_OVER_A.mul(&SSWU_A), SSWU_B.neg());
    assert_eq!(B_OVER_Z_A.mul(&SSWU_Z).mul(&SSWU_A), SSWU_B);
    // The RFC's exceptional x1 has a square g(x1), so the exceptional case takes x1.
    assert!(curve_g(&B_OVER_Z_A).sqrt().is_some());
}

#[test]
fn sswu_branch_identity_holds() {
    // g(Z u^2 x1) = (Z u^2)^3 g(x1) whenever Z^2 u^4 + Z u^2 != 0, and Z is a non-square:
    // the facts that make a root of g(x2) show g(x1) is not a square.
    assert!(SSWU_Z.sqrt().is_none());
    for m in messages().iter().take(16) {
        for u in hash_to_field(m) {
            let (d, z_usq) = sswu_denominator(&u);
            assert!(!d.is_zero());
            let tv1 = d.invert().unwrap();
            let x1 = MINUS_B_OVER_A.mul(&tv1.add(&Fp2::ONE));
            let x2 = z_usq.mul(&x1);
            let k = z_usq.square().mul(&z_usq);
            assert_eq!(curve_g(&x2), k.mul(&curve_g(&x1)));
            assert!(k.sqrt().is_none());
        }
    }
}

/// The SSWU point on E2' of a message's first field element.
fn e2p_point(m: &[u8; 32]) -> (Fp2, Fp2) {
    let u = hash_to_field(m)[0];
    let (d, z_usq) = sswu_denominator(&u);
    let x1 = sswu_x1(&d.invert().unwrap());
    match curve_g(&x1).sqrt() {
        Some(y) => (x1, y),
        None => {
            let x2 = z_usq.mul(&x1);
            (x2, curve_g(&x2).sqrt().unwrap())
        }
    }
}

/// Its image on E2 under the 3-isogeny, encoded.
fn to_e2(q: &(Fp2, Fp2)) -> G2 {
    let parts = iso_parts(&q.0);
    let mut b = [0u8; 96];
    parts[1].mul(&parts[3]).invert().unwrap().to_be(&mut b);
    let mut out = [0u8; 192];
    iso_affine(&parts, &q.1, &Fp2::from_be_plain(&b).unwrap(), &mut out);
    out
}

#[test]
fn adding_on_the_isogenous_curve_matches_adding_the_images() {
    let add = |p: &(Fp2, Fp2), q: &(Fp2, Fp2)| {
        let (n, d) = slope(p, q);
        (!d.is_zero()).then(|| add_with_slope(p, q, &n.mul(&d.invert().unwrap())))
    };
    let a = e2p_point(&[1u8; 32]);
    let b = e2p_point(&[2u8; 32]);
    // A chord, a tangent, and opposite points (whose sum is the identity).
    let chord = add(&a, &b).unwrap();
    assert_eq!(to_e2(&chord), crate::ops::g2_add(&to_e2(&a), &to_e2(&b)).unwrap());
    let tangent = add(&a, &a).unwrap();
    assert_eq!(to_e2(&tangent), crate::ops::g2_add(&to_e2(&a), &to_e2(&a)).unwrap());
    assert!(add(&a, &(a.0, a.1.neg())).is_none());
}

#[test]
fn negated_generator_is_blst_generator_negated() {
    let mut g = unsafe { *blst::blst_p1_generator() };
    unsafe { blst::blst_p1_cneg(&mut g, true) };
    let mut a = blst::blst_p1_affine::default();
    let mut out = [0u8; 96];
    unsafe {
        blst::blst_p1_to_affine(&mut a, &g);
        blst::blst_p1_affine_serialize(out.as_mut_ptr(), &a);
    }
    assert_eq!(out, NEG_G1_GENERATOR);
}

// ---- Sepolia sync aggregate, 2026-12-17 ----

const SEPOLIA: &str = include_str!("../../../../consensus/research/eth/sepolia-2026-12-17.json");
/// The fork version that signs at the attested slot and Sepolia's genesis validators root.
const FORK_VERSION: [u8; 4] = [0x90, 0x00, 0x00, 0x76];
const GENESIS_VALIDATORS_ROOT: &str =
    "d8ea171f3c94aea21ebc42a1ed61052acf3f9209c00e4efbaaddac09ed9b8078";

fn unhex(v: &serde_json::Value) -> Vec<u8> {
    hex::decode(v.as_str().unwrap().trim_start_matches("0x")).unwrap()
}

fn sha_pair(a: &[u8], b: &[u8]) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(a);
    h.update(b);
    h.finalize().into()
}

/// SSZ hash_tree_root of a BeaconBlockHeader.
fn header_root(b: &serde_json::Value) -> [u8; 32] {
    let num = |k: &str| {
        let mut w = [0u8; 32];
        let n: u64 = b[k].as_str().unwrap().parse().unwrap();
        w[..8].copy_from_slice(&n.to_le_bytes());
        w
    };
    let word = |k: &str| -> [u8; 32] { unhex(&b[k]).try_into().unwrap() };
    let leaves = [
        num("slot"),
        num("proposer_index"),
        word("parent_root"),
        word("state_root"),
        word("body_root"),
        [0; 32],
        [0; 32],
        [0; 32],
    ];
    let l1: Vec<[u8; 32]> = leaves.chunks(2).map(|c| sha_pair(&c[0], &c[1])).collect();
    let l2: Vec<[u8; 32]> = l1.chunks(2).map(|c| sha_pair(&c[0], &c[1])).collect();
    sha_pair(&l2[0], &l2[1])
}

struct Case {
    keys: Vec<G1>,
    bits: Vec<u8>,
    signature: [u8; 96],
    signing_root: [u8; 32],
}

fn sepolia() -> Case {
    let v: serde_json::Value = serde_json::from_str(SEPOLIA).unwrap();
    let keys = v["bootstrap"]["data"]["current_sync_committee"]["pubkeys"]
        .as_array()
        .unwrap()
        .iter()
        .map(|k| decompress_g1(&unhex(k).try_into().unwrap()).unwrap())
        .collect();
    let agg = &v["finality"]["data"]["sync_aggregate"];
    let mut fork = [0u8; 32];
    fork[..4].copy_from_slice(&FORK_VERSION);
    let fork_data_root = sha_pair(&fork, &hex::decode(GENESIS_VALIDATORS_ROOT).unwrap());
    let mut domain = [0u8; 32];
    domain[0] = 7;
    domain[4..].copy_from_slice(&fork_data_root[..28]);
    let attested = header_root(&v["finality"]["data"]["attested_header"]["beacon"]);
    Case {
        keys,
        bits: unhex(&agg["sync_committee_bits"]),
        signature: unhex(&agg["sync_committee_signature"]).try_into().unwrap(),
        signing_root: sha_pair(&attested, &domain),
    }
}

impl Case {
    fn participants(&self) -> Vec<&G1> {
        (0..self.keys.len())
            .filter(|i| self.bits[i / 8] & (1 << (i % 8)) != 0)
            .map(|i| &self.keys[i])
            .collect()
    }
}

#[test]
fn sepolia_sync_aggregate_is_accepted() {
    let c = sepolia();
    assert_eq!(c.keys.len(), 512);
    let agg = aggregate(c.participants()).unwrap();
    let h = hints(&c.signing_root);
    assert!(verify(&agg, &c.signing_root, &h, &c.signature));
}

#[test]
fn sepolia_with_one_signature_bit_changed_is_refused() {
    let c = sepolia();
    let agg = aggregate(c.participants()).unwrap();
    let h = hints(&c.signing_root);
    for (byte, bit) in [(5usize, 0u8), (50, 3), (95, 7)] {
        let mut s = c.signature;
        s[byte] ^= 1 << bit;
        assert!(!verify(&agg, &c.signing_root, &h, &s), "byte {byte} bit {bit}");
    }
}

#[test]
fn sepolia_without_one_participant_is_refused() {
    let c = sepolia();
    let mut p = c.participants();
    p.remove(17);
    let agg = aggregate(p).unwrap();
    assert!(!verify(&agg, &c.signing_root, &hints(&c.signing_root), &c.signature));
}

#[test]
fn sepolia_signature_does_not_verify_another_message() {
    let c = sepolia();
    let agg = aggregate(c.participants()).unwrap();
    let mut m = c.signing_root;
    m[0] ^= 1;
    // The other message's own hints are accepted by hash_to_g2; the pairing differs.
    let h = hints(&m);
    assert!(hash_to_g2(&m, &h).is_some());
    assert!(!verify(&agg, &m, &h, &c.signature));
}

#[test]
fn identity_inputs_are_refused() {
    let mut id48 = [0u8; 48];
    id48[0] = 0xc0;
    assert_eq!(decompress_g1(&id48), None);
    let mut id96 = [0u8; 96];
    id96[0] = 0x40;
    let m = [3u8; 32];
    assert!(!verify(&id96, &m, &hints(&m), &[0u8; 96]));
    assert_eq!(aggregate(core::iter::empty()), None);
}
