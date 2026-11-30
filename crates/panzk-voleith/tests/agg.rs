//! The aggregate: the corrections and `d` committed on the spine, the checks proved by the
//! Quicksilver coprocessor. Completeness, a lying prover, and one rejection per message.

use panzk_voleith::agg::{AggProof, prove_agg, prove_agg_unchecked, verify_agg};
use panzk_voleith::field::Gf;
use panzk_voleith::{Instance, Params, VoleError};
use panzk_xorand::Circuit;

/// Inputs `x0 x1 x2 x3`; `w4 = x0 x1 + x2`; `w5 = w4 + x0` (derived);
/// `w6 = w4 w5 + x3`; `w7 = (x1 + 1)(w6 + x2)`; `w8 = 1 + w7 + x3` (derived).
const TEXT: &str = "xorand inputs 4 rows 5 outputs 2
4 | 0 0 | 0 1 | 0 2
5 | 1 | 0 4 | 0 0
6 | 0 4 | 0 5 | 0 3
7 | 1 1 | 0 6 2 | 0
8 | 0 | 0 | 1 7 3
0 8
0 6 7";

fn instance<'a>(c: &'a Circuit, pin: &[bool]) -> Instance<'a> {
    let w = c.eval(pin);
    let claims = c.outputs().iter().map(|l| (l.clone(), l.eval(&w))).collect();
    Instance { circuit: c, fixed: vec![(3, pin[3])], claims }
}

#[test]
fn honest_aggregates_verify() {
    let c = Circuit::parse(TEXT).unwrap();
    for p in [Params::qrom_s(), Params::faest_128f()] {
        for pin in [[true, false, true, true], [false, true, true, false]] {
            let inst = instance(&c, &pin);
            let proof = prove_agg(inst.clone(), &p, c.eval(&pin), [3; 32]).unwrap();
            assert_eq!(verify_agg(&inst, &p, &proof), Ok(()), "{} {pin:?}", p.name);
        }
    }
}

/// A prover whose wires break the row of `w6` (it flips `w6`, keeping the claims its wires
/// give): the Quicksilver sum is then wrong, and the outer sumcheck cannot hide it.
#[test]
fn a_broken_row_from_a_liar_is_rejected() {
    let c = Circuit::parse(TEXT).unwrap();
    let pin = [true, true, false, true];
    let mut w = c.eval(&pin);
    w[6] ^= true;
    let claims = c.outputs().iter().map(|l| (l.clone(), l.eval(&w))).collect();
    let inst = Instance { circuit: &c, fixed: vec![(3, pin[3])], claims };
    let p = Params::qrom_f();
    let proof = prove_agg_unchecked(inst.clone(), &p, w, [5; 32]).unwrap();
    assert_eq!(verify_agg(&inst, &p, &proof), Err(VoleError::Quicksilver));
}

#[test]
fn each_tampered_message_is_rejected() {
    let c = Circuit::parse(TEXT).unwrap();
    let pin = [false, false, true, true];
    let inst = instance(&c, &pin);
    let p = Params::qrom_f();
    let proof = prove_agg(inst.clone(), &p, c.eval(&pin), [9; 32]).unwrap();
    let check = |t: &AggProof| verify_agg(&inst, &p, t);
    assert_eq!(check(&proof), Ok(()));

    // H(c_i) enters the consistency hash of the columns whose hidden-index bit is set; for a
    // tree whose bit pattern leaves it out there, the inner sumcheck's hash claim catches it.
    for i in [0, 5, 31] {
        let mut t = proof.clone();
        t.hc[i][2] ^= 1 << 7;
        assert!(matches!(check(&t), Err(VoleError::Consistency | VoleError::Quicksilver)), "hc {i}");
    }
    // A mask block moves q*, so the outer sum's claim.
    let mut t = proof.clone();
    t.cstar[4] += Gf::ONE;
    assert_eq!(check(&t), Err(VoleError::Quicksilver));
    let mut t = proof.clone();
    t.qs.finals[1] += Gf::Y;
    assert_eq!(check(&t), Err(VoleError::Quicksilver));
    let mut t = proof.clone();
    t.qs.outer[0][1] += Gf::ONE;
    assert_eq!(check(&t), Err(VoleError::Quicksilver));
    // A column value: the inner check, or (if it is consistent with that) the PCS opening.
    let mut t = proof.clone();
    t.qs.cols[2] += Gf::ONE;
    assert!(matches!(check(&t), Err(VoleError::Quicksilver | VoleError::Commitment)));
    let mut t = proof.clone();
    t.qs.cols.pop();
    assert_eq!(check(&t), Err(VoleError::Shape("cols")));
    let mut t = proof.clone();
    t.openings[3].siblings[1][0] ^= 1;
    assert_eq!(check(&t), Err(VoleError::Commitment));
    let mut t = proof.clone();
    t.u_hash[0] ^= 1;
    assert_eq!(check(&t), Err(VoleError::Consistency));
    let mut t = proof.clone();
    t.msg3.b_tilde += Gf::ONE;
    assert!(matches!(check(&t), Err(VoleError::Quicksilver | VoleError::Grinding | VoleError::Commitment)));
    let mut t = proof.clone();
    t.ctr ^= 1;
    assert!(matches!(check(&t), Err(VoleError::Grinding | VoleError::Commitment)));
    // Another statement under the same proof.
    let other = instance(&c, &[false, false, true, false]);
    assert!(verify_agg(&other, &p, &proof).is_err());
}

/// The aggregate of one SHA-256 compression under the QROM set.
#[test]
fn a_compression_aggregates() {
    use dsig_realcrypto::sha256::{H0, compress};
    use panzk_xorand::{sha256, sha256_inputs};
    let c = sha256();
    let block = [0x5au8; 64];
    let mut h = H0;
    compress(&mut h, &block);
    let pin = sha256_inputs(&H0, &block);
    let fixed = (0..256u32).map(|j| (j, pin[j as usize])).collect();
    let claims = c.outputs().iter().enumerate().map(|(j, l)| (l.clone(), (h[j / 32] >> (j % 32)) & 1 == 1)).collect();
    let inst = Instance { circuit: c, fixed, claims };
    let p = Params::qrom_s();
    let proof = prove_agg(inst.clone(), &p, c.eval(&pin), [1; 32]).unwrap();
    assert_eq!(verify_agg(&inst, &p, &proof), Ok(()));
}
