//! The SHA-256 compression circuit proved by VOLE-in-the-head + Quicksilver.
//! Proving test: run on a build box, not on the shared Mac.

use dsig_field::rng::XofRng;
use dsig_realcrypto::sha256::{H0, compress};
use panzk_voleith::{Instance, Params, VoleError, prove, prove_unchecked, verify};
use panzk_xorand::{Circuit, sha256, sha256_inputs};

fn statement<'a>(c: &'a Circuit, pin: &[bool], h: &[u32; 8]) -> Instance<'a> {
    let fixed = (0..256u32).map(|j| (j, pin[j as usize])).collect();
    let claims = c.outputs().iter().enumerate().map(|(j, l)| (l.clone(), (h[j / 32] >> (j % 32)) & 1 == 1)).collect();
    Instance { circuit: c, fixed, claims }
}

fn block(seed: u8) -> ([u8; 64], [u32; 8]) {
    let mut b = [0u8; 64];
    XofRng::from_seed([seed; 32]).fill(&mut b);
    let mut h = H0;
    compress(&mut h, &b);
    (b, h)
}

#[test]
fn a_compression_proves_and_its_digest_is_bound() {
    let c = sha256();
    let (b, h) = block(1);
    let pin = sha256_inputs(&H0, &b);
    for p in [Params::faest_128s(), Params::qrom_s()] {
        let inst = statement(c, &pin, &h);
        let proof = prove(inst.clone(), &p, c.eval(&pin), [9; 32]).unwrap();
        assert_eq!(verify(&inst, &p, &proof), Ok(()), "{}", p.name);
        // The same proof under a digest with one bit flipped is another statement.
        let mut h2 = h;
        h2[3] ^= 1 << 17;
        assert!(verify(&statement(c, &pin, &h2), &p, &proof).is_err());
    }
}

/// A prover that claims a wrong digest bit with an honest compression: the claim row fails.
#[test]
fn a_wrong_digest_from_a_liar_is_rejected_by_quicksilver() {
    let c = sha256();
    let (b, h) = block(2);
    let pin = sha256_inputs(&H0, &b);
    let mut h2 = h;
    h2[7] ^= 1 << 31;
    let p = Params::qrom_f();
    let inst = statement(c, &pin, &h2);
    let proof = prove_unchecked(inst.clone(), &p, c.eval(&pin), [3; 32]).unwrap();
    assert_eq!(verify(&inst, &p, &proof), Err(VoleError::Quicksilver));
}

/// A liar who sets the last output wire to the claimed (wrong) bit: the claim now holds on its
/// assignment, but the row that defines the wire does not.
#[test]
fn a_forged_output_wire_is_rejected_by_quicksilver() {
    let c = sha256();
    let (b, h) = block(3);
    let pin = sha256_inputs(&H0, &b);
    let mut w = c.eval(&pin);
    let o = c.output_wire(255).unwrap();
    w[o] ^= true;
    let mut h2 = h;
    h2[7] ^= 1 << 31;
    let p = Params::faest_128s();
    let inst = statement(c, &pin, &h2);
    assert!(inst.claims.iter().all(|(l, v)| l.eval(&w) == *v));
    let proof = prove_unchecked(inst.clone(), &p, w, [4; 32]).unwrap();
    assert_eq!(verify(&inst, &p, &proof), Err(VoleError::Quicksilver));
}
