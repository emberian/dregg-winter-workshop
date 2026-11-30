//! The aggregate: the corrections and `d` committed on the spine, the checks proved by the
//! Quicksilver coprocessor. Completeness, a lying prover, and one rejection per message.

use panzk_voleith::agg::{AggProof, Lie, hidden_of, prove_agg, prove_agg_lying, verify_agg};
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
    for p in [Params::qrom_s(), Params::qrom_agg(), Params::faest_128f()] {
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
    let proof = prove_agg_lying(inst.clone(), &p, w, [5; 32], Lie::None).unwrap();
    assert_eq!(verify_agg(&inst, &p, &proof), Err(VoleError::Quicksilver));
}

/// Lies made inside Fiat-Shamir, each caught by the check it targets.
#[test]
fn each_lie_is_rejected_by_its_check() {
    let c = Circuit::parse(TEXT).unwrap();
    let pin = [false, false, true, true];
    let inst = instance(&c, &pin);
    let p = Params::qrom_f();
    let lie = |l: Lie| verify_agg(&inst, &p, &prove_agg_lying(inst.clone(), &p, c.eval(&pin), [9; 32], l).unwrap());
    assert_eq!(lie(Lie::None), Ok(()));
    // A wrong H(c_i) for a tree whose hidden index is nonzero: the consistency hash.
    assert!(matches!(lie(Lie::Hash(5)), Err(VoleError::Consistency | VoleError::Linear)));
    // A wrong mask block moves q*, so the outer sumcheck's claim (when D_i is nonzero).
    assert!(matches!(lie(Lie::Mask(17)), Err(VoleError::Quicksilver | VoleError::Linear)));
    // A committed table that differs from what the coprocessor proved: only the PCS opening sees
    // the table itself.
    for t in [0, 3, 5] {
        assert_eq!(lie(Lie::TableBit(t)), Err(VoleError::Commitment), "table bit {t}");
    }
}

/// A lie aimed at a tree whose hidden index is zero: `D_i = 0`, so that tree's `H(c_i)` is
/// absent from the consistency hash and its mask block from `q*`. Only the inner sumcheck's
/// batched claims bind them, and they must reject. Found by search over seeds: about one proof in
/// `2^k` has the targeted tree's hidden index zero.
#[test]
fn lies_hidden_from_the_plain_checks_are_rejected_by_the_linear_claims() {
    let c = Circuit::parse(TEXT).unwrap();
    let pin = [true, false, false, true];
    let inst = instance(&c, &pin);
    let p = Params::qrom_f();
    let mut found = [false; 2];
    for s in 0..4096u32 {
        let tree = 1 + (s as usize % (p.tau() - 1));
        let seed = [s as u8, (s >> 8) as u8, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7];
        let which = (s / 64) as usize % 2;
        if found[which] {
            continue;
        }
        let l = if which == 0 { Lie::Hash(tree - 1) } else { Lie::Mask(tree - 1) };
        let proof = prove_agg_lying(inst.clone(), &p, c.eval(&pin), seed, l).unwrap();
        if hidden_of(&inst, &p, &proof).unwrap()[tree] != 0 {
            continue;
        }
        assert_eq!(verify_agg(&inst, &p, &proof), Err(VoleError::Linear), "{l:?} with tree {tree} hidden at 0");
        found[which] = true;
        if found == [true, true] {
            break;
        }
    }
    assert_eq!(found, [true, true], "a seed with the targeted tree hidden at 0");
}

/// Messages altered after the fact. Those absorbed before the grinding counter change `Delta`
/// and fail the grinding (this checks their binding, not their own checks, which the lies above
/// do); the later ones reach their own checks.
#[test]
fn each_tampered_message_is_rejected() {
    let c = Circuit::parse(TEXT).unwrap();
    let pin = [false, false, true, true];
    let inst = instance(&c, &pin);
    let p = Params::qrom_f();
    let proof = prove_agg(inst.clone(), &p, c.eval(&pin), [9; 32]).unwrap();
    let check = |t: &AggProof| verify_agg(&inst, &p, t);
    assert_eq!(check(&proof), Ok(()));
    let before_ctr: [fn(&mut AggProof); 4] = [
        |t| t.hc[3][0] ^= 1,
        |t| t.cstar[2] += Gf::ONE,
        |t| t.u_hash[0] ^= 1,
        |t| t.msg3.b_tilde += Gf::ONE,
    ];
    for (n, f) in before_ctr.iter().enumerate() {
        let mut t = proof.clone();
        f(&mut t);
        assert!(matches!(check(&t), Err(VoleError::Grinding | VoleError::Commitment)), "message {n}");
    }
    let mut t = proof.clone();
    t.qs.finals[1] += Gf::Y;
    assert_eq!(check(&t), Err(VoleError::Quicksilver));
    let mut t = proof.clone();
    t.qs.outer[0][1] += Gf::ONE;
    assert_eq!(check(&t), Err(VoleError::Quicksilver));
    let mut t = proof.clone();
    t.qs.inner[2][0] += Gf::ONE;
    assert_eq!(check(&t), Err(VoleError::Linear));
    // A column value: the inner check, which runs before the PCS opening.
    let mut t = proof.clone();
    t.qs.cols[2] += Gf::ONE;
    assert_eq!(check(&t), Err(VoleError::Linear));
    let mut t = proof.clone();
    t.qs.cols.pop();
    assert_eq!(check(&t), Err(VoleError::Shape("cols")));
    let mut t = proof.clone();
    t.openings[3].siblings[1][0] ^= 1;
    assert_eq!(check(&t), Err(VoleError::Commitment));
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
