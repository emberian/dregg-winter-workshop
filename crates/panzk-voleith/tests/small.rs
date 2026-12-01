//! The protocol on a five-row circuit: completeness, the simulator, and one rejection per
//! check of the verifier.

use panzk_voleith::field::Gf;
use panzk_voleith::vole::SeedLen;
use panzk_voleith::{Chall3, Instance, Level, Masking, Params, VoleError, challenges, prove, prove_unchecked, simulate, verify, verify_core};
use panzk_xorand::{Circuit, Lin};

/// Inputs `x0 x1 x2 x3`; `w4 = x0 x1 + x2`; `w5 = w4 + x0` (linear, derived);
/// `w6 = w4 w5 + x3`; `w7 = (x1 + 1)(w6 + x2)`; `w8 = 1 + w7 + x3` (linear, `A = 0`).
const TEXT: &str = "xorand inputs 4 rows 5 outputs 2
4 | 0 0 | 0 1 | 0 2
5 | 1 | 0 4 | 0 0
6 | 0 4 | 0 5 | 0 3
7 | 1 1 | 0 6 2 | 0
8 | 0 | 0 | 1 7 3
0 8
0 6 7";

fn circuit() -> Circuit {
    Circuit::parse(TEXT).unwrap()
}

/// `x3` public, `x0 x1 x2` secret, both outputs claimed.
fn instance<'a>(c: &'a Circuit, pin: &[bool]) -> Instance<'a> {
    let w = c.eval(pin);
    let claims = c.outputs().iter().map(|l| (l.clone(), l.eval(&w))).collect();
    Instance { circuit: c, fixed: vec![(3, pin[3])], claims }
}

fn params() -> [Params; 4] {
    [Params::faest_128f(), Params::faest_128s(), Params::qrom_f(), Params::qrom_s()]
}

#[test]
fn honest_proofs_verify() {
    let c = circuit();
    for p in params() {
        for pin in [[true, false, true, true], [true, true, false, false], [false, false, false, true]] {
            let inst = instance(&c, &pin);
            let proof = prove(inst.clone(), &p, c.eval(&pin), [7; 32]).unwrap();
            assert_eq!(verify(&inst, &p, &proof), Ok(()), "{} {pin:?}", p.name);
        }
    }
}

#[test]
fn the_shape_commits_inputs_and_nonlinear_rows_only() {
    let c = circuit();
    let inst = instance(&c, &[true, false, true, true]);
    let s = panzk_voleith::Shape::new(&inst, &Params::faest_128f()).unwrap();
    // x0 x1 x2 and w4 w6 w7; w5 and w8 are derived, x3 is fixed.
    assert_eq!(s.ell, 6);
    assert_eq!(s.constraints(&inst), 3 + 2);
}

#[test]
fn a_false_claim_is_refused_by_the_prover_and_rejected_from_a_liar() {
    let c = circuit();
    let pin = [true, false, true, true];
    let p = Params::faest_128f();
    let mut inst = instance(&c, &pin);
    inst.claims[1].1 ^= true;
    assert_eq!(prove(inst.clone(), &p, c.eval(&pin), [1; 32]), Err(VoleError::Witness));
    let proof = prove_unchecked(inst.clone(), &p, c.eval(&pin), [1; 32]).unwrap();
    assert_eq!(verify(&inst, &p, &proof), Err(VoleError::Quicksilver));
}

/// A liar flips the committed wire `w6`: row `w6 = w4 w5 + x3` fails (and so does the row of
/// `w7` that reads it, unless it happens to hold), while every claim is kept true by also
/// changing the claims' public values to the liar's wires.
#[test]
fn a_witness_failing_one_row_is_rejected_by_quicksilver() {
    let c = circuit();
    let pin = [true, false, true, true];
    for p in params() {
        let mut w = c.eval(&pin);
        w[6] ^= true;
        assert!(!c.sat(&w));
        let claims = c.outputs().iter().map(|l| (l.clone(), l.eval(&w))).collect();
        let inst = Instance { circuit: &c, fixed: vec![(3, pin[3])], claims };
        let proof = prove_unchecked(inst.clone(), &p, w, [2; 32]).unwrap();
        assert_eq!(verify(&inst, &p, &proof), Err(VoleError::Quicksilver), "{}", p.name);
    }
}

/// A liar changes the derived wire `w5` in its own assignment: it is not committed, so the
/// verifier's key for it is still `q_4 + Delta`, and the row of `w6` that reads it fails.
#[test]
fn a_derived_wire_cannot_be_changed() {
    let c = circuit();
    let pin = [true, true, true, false];
    let p = Params::faest_128f();
    let mut w = c.eval(&pin);
    w[5] ^= true;
    let inst = instance(&c, &pin);
    let proof = prove_unchecked(inst.clone(), &p, w, [3; 32]).unwrap();
    assert_eq!(verify(&inst, &p, &proof), Err(VoleError::Quicksilver));
}

#[test]
fn each_tampered_message_is_rejected_by_its_check() {
    let c = circuit();
    let pin = [false, true, true, true];
    let p = Params::faest_128s();
    let inst = instance(&c, &pin);
    let proof = prove(inst.clone(), &p, c.eval(&pin), [4; 32]).unwrap();
    let (c1, c2, c3) = challenges(&inst, &p, &proof).unwrap();
    let core = |pr: &panzk_voleith::Proof| verify_core(&inst, &p, &pr.msg1, &pr.msg2, &pr.msg3, &pr.openings, &c1, &c2, &c3, Masking::Full);
    assert_eq!(core(&proof), Ok(()));

    // A correction enters the keys only through the columns whose hidden-index bit is set, so
    // the tampered trees are ones with a nonzero hidden index (tree i's correction is
    // corrections[i - 1]).
    let (hidden, _) = panzk_voleith::decode_delta(&p, &c3);
    let used: Vec<usize> = (1..p.tau()).filter(|&i| hidden[i] != 0).collect();
    assert!(used.len() >= 2);
    let mut t = proof.clone();
    t.msg1.corrections[used[0] - 1][0] ^= 1 << 5;
    assert_eq!(core(&t), Err(VoleError::Consistency));

    let mut t = proof.clone();
    t.msg1.corrections[used[1] - 1][0] ^= 1 << 63 | 1;
    assert_eq!(core(&t), Err(VoleError::Consistency));

    let mut t = proof.clone();
    t.openings[2].siblings[4][0] ^= 1;
    assert_eq!(core(&t), Err(VoleError::Commitment));

    let mut t = proof.clone();
    t.openings[10].com[31] ^= 0x80;
    assert_eq!(core(&t), Err(VoleError::Commitment));

    let mut t = proof.clone();
    t.openings[10].com[49] ^= 0x01;
    assert_eq!(core(&t), Err(VoleError::Commitment));

    // A 128-bit key with a nonzero byte past its length: AES-128 and the leaf oracle read only
    // the first 16 bytes, so only the shape check refuses this second encoding of the opening.
    let mut t = proof.clone();
    t.openings[1].siblings[0][20] ^= 1;
    assert_eq!(core(&t), Err(VoleError::Shape("openings")));

    let mut t = proof.clone();
    t.msg1.h_com[0] ^= 1;
    assert_eq!(core(&t), Err(VoleError::Commitment));

    let mut t = proof.clone();
    t.msg2.u_hash[1] ^= 1 << 40;
    assert_eq!(core(&t), Err(VoleError::Consistency));

    let mut t = proof.clone();
    t.msg2.h_v[7] ^= 2;
    assert_eq!(core(&t), Err(VoleError::Consistency));

    // A flipped bit of d moves one committed wire: a row that reads it fails.
    for bit in 0..6 {
        let mut t = proof.clone();
        t.msg2.d[0] ^= 1 << bit;
        assert_eq!(core(&t), Err(VoleError::Quicksilver), "d bit {bit}");
    }

    let mut t = proof.clone();
    t.msg3.b_tilde += Gf::ONE;
    assert_eq!(core(&t), Err(VoleError::Quicksilver));

    let mut t = proof.clone();
    t.msg3.a_tilde += Gf::Y;
    assert_eq!(core(&t), Err(VoleError::Quicksilver));

    // Padding past `ell` must be zero. `lhat` is whole 320-bit blocks, so a correction has no
    // padding bits; a correction one word too long is refused by its length.
    let mut t = proof.clone();
    t.msg2.d[0] ^= 1 << 6;
    assert_eq!(core(&t), Err(VoleError::Shape("d or u_hash")));
    // The last bit of a correction is the top bit of the hash mask. A flip there in a tree whose
    // hidden index makes the correction count moves that column's key off the consistency hash.
    let mut t = proof.clone();
    let last = t.msg1.corrections[used[0] - 1].len() - 1;
    t.msg1.corrections[used[0] - 1][last] ^= 1 << 63;
    assert_eq!(core(&t), Err(VoleError::Consistency));
    let mut t = proof.clone();
    t.msg1.corrections[0].push(0);
    assert_eq!(core(&t), Err(VoleError::Shape("corrections")));
    let mut t = proof.clone();
    t.msg2.u_hash.push(0);
    assert_eq!(core(&t), Err(VoleError::Shape("d or u_hash")));

    // The Fiat-Shamir verifier: a different counter breaks the grinding (or, with probability
    // 2^-7, gives other hidden leaves, which the openings no longer match).
    let mut t = proof.clone();
    t.ctr += 1;
    assert!(matches!(verify(&inst, &p, &t), Err(VoleError::Grinding | VoleError::Commitment)));
}

#[test]
fn the_statement_is_bound() {
    let c = circuit();
    let pin = [true, false, true, true];
    let p = Params::faest_128f();
    let inst = instance(&c, &pin);
    let proof = prove(inst.clone(), &p, c.eval(&pin), [5; 32]).unwrap();
    // Another fixed value of x3 (with the claims of that pin) is another statement.
    let other = instance(&c, &[true, false, true, false]);
    assert_ne!(verify(&other, &p, &proof), Ok(()));
    // The proof does not verify under the other parameter set.
    assert!(verify(&inst, &Params::faest_128s(), &proof).is_err());
}

#[test]
fn simulated_transcripts_pass_the_interactive_verifier() {
    let c = circuit();
    for p in [Params::faest_128s(), Params::qrom_s()] {
        let inst = instance(&c, &[true, true, false, true]);
        for s in 0..4u8 {
            let c1 = [s; 50];
            let c2 = [s ^ 0x55; 50];
            let c3: Chall3 = core::array::from_fn(|i| (s as u64 + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15).rotate_left(7 * i as u32));
            let (m1, m2, m3, op) = simulate(&inst, &p, &c1, &c2, &c3, [s; 32]).unwrap();
            assert_eq!(verify_core(&inst, &p, &m1, &m2, &m3, &op, &c1, &c2, &c3, Masking::Full), Ok(()), "{}", p.name);
            // The simulator's transcript is built for its challenges: under another chall2 the
            // Quicksilver equation fails, under another chall1 the consistency check.
            let c2x = [s ^ 0xaa; 50];
            assert_eq!(verify_core(&inst, &p, &m1, &m2, &m3, &op, &c1, &c2x, &c3, Masking::Full), Err(VoleError::Quicksilver));
            let c1x = [s ^ 1; 50];
            assert_eq!(verify_core(&inst, &p, &m1, &m2, &m3, &op, &c1x, &c2, &c3, Masking::Full), Err(VoleError::Consistency));
        }
    }
}

#[test]
fn malformed_instances_are_refused() {
    let c = circuit();
    let p = Params::faest_128f();
    let w = c.eval(&[true; 4]);
    let bad_fixed = Instance { circuit: &c, fixed: vec![(5, true)], claims: vec![] };
    assert_eq!(prove(bad_fixed, &p, w.clone(), [0; 32]).err(), Some(VoleError::Fixed));
    let wrong_value = Instance { circuit: &c, fixed: vec![(1, false)], claims: vec![] };
    assert_eq!(prove(wrong_value, &p, w.clone(), [0; 32]).err(), Some(VoleError::Witness));
    let twice = Instance { circuit: &c, fixed: vec![(1, true), (1, true)], claims: vec![] };
    assert_eq!(panzk_voleith::Shape::new(&twice, &p).err(), Some(VoleError::Fixed));
    let past = Instance { circuit: &c, fixed: vec![], claims: vec![(Lin { c: false, ws: vec![9] }, true)] };
    assert_eq!(panzk_voleith::Shape::new(&past, &p).err(), Some(VoleError::Claim));
    let empty = Instance { circuit: &c, fixed: vec![], claims: vec![] };
    // One tree of depth 16 with the most grinding is a 2^32 space of challenges.
    let weak = Params { name: "weak", k: vec![16], w_grind: 16, ..Params::faest_128s() };
    assert_eq!(panzk_voleith::Shape::new(&empty, &weak).err(), Some(VoleError::Params));
    let short = Params { name: "short", k: vec![8; 15], w_grind: 7, ..Params::faest_128s() };
    assert_eq!(panzk_voleith::Shape::new(&empty, &short).err(), Some(VoleError::Params));
    let deep = Params { name: "deep", k: vec![17; 8], ..Params::faest_128s() };
    assert_eq!(panzk_voleith::Shape::new(&empty, &deep).err(), Some(VoleError::Params));
}

/// Each of the QROM level's conditions, broken by one parameter, is refused; the shipped sets
/// meet all of them.
#[test]
fn qrom_sets_below_any_round_bound_are_refused() {
    let q = Params::qrom_s();
    assert_eq!(q.check(), Ok(()));
    assert_eq!(Params::qrom_f().check(), Ok(()));
    assert!(q.rbr_bits().iter().all(|&b| b >= 265), "{:?}", q.rbr_bits());
    // Delta round: n_Delta + w_grind = 265 leaves 2 * 2^-265 = 2^-264.
    let mut k = q.k.clone();
    k[0] -= 1;
    assert_eq!(Params { k, ..q.clone() }.check(), Err(VoleError::Params));
    // Consistency round: three rows are 960 bits < 3 * 250 + 265.
    assert_eq!(Params { hash_rows: 3, ..q.clone() }.check(), Err(VoleError::Params));
    // FAEST-128s's two rows meet the classical round but not the QROM one.
    assert_eq!(Params { level: Level::Qrom, seed: SeedLen::L256, ..Params::faest_128s() }.check(), Err(VoleError::Params));
    // 320 trees of depth 1 meet the three round bounds, but tree 256's leaf-expansion tweak
    // would equal tree 0's root-node tweak (256 = 0 ^ (1 << 8)).
    let wide = Params { name: "wide", k: vec![1; 320], w_grind: 0, ..q.clone() };
    assert!(wide.rbr_bits().iter().all(|&b| b >= 265), "{:?}", wide.rbr_bits());
    assert_eq!(wide.check(), Err(VoleError::Params));
    // 128-bit keys are refused at the QROM level.
    assert_eq!(Params { seed: SeedLen::L128, ..q.clone() }.check(), Err(VoleError::Params));
    // FAEST-128s with a 144-bit hash, as shipped before, fails its own (classical) consistency
    // round: 3 * 121 + 127 bits are needed.
    assert_eq!(Params { hash_rows: 1, ..Params::faest_128s() }.check(), Err(VoleError::Params));
}

/// With no grinding, every counter is accepted.
#[test]
fn a_parameter_set_without_grinding_proves() {
    let c = circuit();
    let pin = [true, true, false, true];
    let p = Params { name: "no-grind", k: vec![8; 16], w_grind: 0, ..Params::faest_128s() };
    let inst = instance(&c, &pin);
    let proof = prove(inst.clone(), &p, c.eval(&pin), [6; 32]).unwrap();
    assert_eq!(proof.ctr, 0);
    assert_eq!(verify(&inst, &p, &proof), Ok(()));
}

/// The shipped sets as Lean's `VoleQsRbr.Params` reads them (`nΔ, w, r, fieldBits, B`): the
/// round theorems there are instantiated at `qromS`, `faest128s` and `faest128f`, whose `ok` is
/// checked by `decide`. A change to a set here without the Lean instance fails this test.
#[test]
fn shipped_sets_are_the_lean_instances() {
    let view = |p: &Params| (p.n_delta(), p.w_grind as usize, p.hash_rows, 320, p.level.rbr_bits());
    assert_eq!(view(&Params::qrom_s()), (250, 16, 4, 320, 265));
    assert_eq!(view(&Params::qrom_f()), (250, 16, 4, 320, 265));
    assert_eq!(view(&Params::faest_128s()), (121, 7, 2, 320, 127));
    assert_eq!(view(&Params::faest_128f()), (120, 8, 2, 320, 127));
}

#[test]
fn linked_round_check_enforces_four_rounds_and_link_error() {
    let q = Params::qrom_s();
    assert!(q.qrom_bits() >= 128.0);
    // 3-rep GF(2^128) MAC link = 384 bits passes the 4-round QROM envelope.
    assert_eq!(q.check_linked(384), Ok(()));
    assert!(q.qrom_bits_linked(384) >= 128.0);
    // 1-rep or 2-rep MAC links fall below the QROM per-round bar (265 bits) and are refused.
    assert_eq!(q.check_linked(128), Err(VoleError::Params));
    assert_eq!(q.check_linked(256), Err(VoleError::Params));
    // Two rounds at 265 bits sum to 2^-264 < 264.35, failing the 4-round QROM envelope.
    assert_eq!(q.check_linked(265), Err(VoleError::Params));
    assert_eq!(q.check_linked(266), Ok(()));
}
