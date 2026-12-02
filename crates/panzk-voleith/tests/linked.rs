//! Late claims: claims whose forms come from a challenge drawn after the witness is committed
//! (`prove_linked` / `verify_linked`), as the passkey's MAC link uses them.

use panzk_voleith::{Instance, Params, commit_linked, link_challenge, linked_commitment, prove, prove_linked, verify, verify_linked};
use panzk_xorand::{Circuit, Lin};

/// Two secret inputs feeding nonlinear rows, one public input.
const TEXT: &str = "xorand inputs 4 rows 5 outputs 0
4 | 0 0 | 0 1 | 0 2
5 | 1 | 0 4 | 0 0
6 | 0 4 | 0 5 | 0 3
7 | 1 1 | 0 6 2 | 0
8 | 0 | 0 | 1 7 3";

/// The forms a challenge selects: for each of 4 bits of it, the XOR of the wires its bits pick.
fn forms(chall: &[u8]) -> Vec<Lin> {
    (0..4).map(|k| Lin { c: chall[k] & 1 == 1, ws: (0..9u32).filter(|&i| (chall[k + 4] >> (i % 8)) & 1 == 1).collect() }).collect()
}

#[test]
fn late_claims_bind_to_the_challenge_and_the_external_commitment() {
    let c = Circuit::parse(TEXT).unwrap();
    let inst = Instance { circuit: &c, fixed: vec![(3, true)], claims: vec![] };
    let w = c.eval(&[true, false, true, true]);
    let p = Params::faest_128f();
    let ext = b"the other proof's commitment";
    let (proof, late) = prove_linked(inst.clone(), &p, w.clone(), [4; 32], ext, |ch| {
        forms(ch).into_iter().map(|l| { let v = l.eval(&w); (l, v) }).collect()
    })
    .unwrap();
    // The verifier recomputes the forms from the challenge and takes only the values from the
    // prover (in the MAC link, the revealed m).
    let ch = link_challenge(&inst, &p, &proof, ext).unwrap();
    let expect: Vec<(Lin, bool)> = forms(&ch).into_iter().zip(&late).map(|(l, (_, v))| (l, *v)).collect();
    assert_eq!(expect, late, "the prover's forms are the challenge's");
    assert_eq!(verify_linked(&inst, &p, &proof, ext, &expect), Ok(()));
    // A wrong revealed value.
    for k in 0..expect.len() {
        let mut bad = expect.clone();
        bad[k].1 ^= true;
        assert!(verify_linked(&inst, &p, &proof, ext, &bad).is_err(), "late claim {k} with its value flipped is rejected");
    }
    // Another external commitment changes the challenge.
    assert!(verify_linked(&inst, &p, &proof, b"another commitment", &expect).is_err(), "the external commitment is bound");
    // The forms of another challenge.
    let other = forms(&[0x55u8; 32]);
    let moved: Vec<(Lin, bool)> = other.into_iter().map(|l| { let v = l.eval(&w); (l, v) }).collect();
    assert_ne!(moved, expect);
    assert!(verify_linked(&inst, &p, &proof, ext, &moved).is_err(), "claims not from this challenge are rejected");
    // A linked proof is not a plain one, and the plain path is unchanged.
    assert!(verify(&inst, &p, &proof).is_err());
    let plain = prove(inst.clone(), &p, w, [4; 32]).unwrap();
    assert_eq!(verify(&inst, &p, &plain), Ok(()));
}

#[test]
fn a_late_claim_the_wires_do_not_satisfy_is_refused_by_the_prover() {
    let c = Circuit::parse(TEXT).unwrap();
    let inst = Instance { circuit: &c, fixed: vec![(3, true)], claims: vec![] };
    let w = c.eval(&[true, false, true, true]);
    let r = prove_linked(inst, &Params::faest_128f(), w.clone(), [4; 32], b"x", |_| vec![(Lin { c: false, ws: vec![0] }, !w[0])]);
    assert!(r.is_err());
}

/// The two-step prover gives the proof the one-step one does, and the verifier recomputes the
/// commitment digest the other proof absorbed before drawing its challenge.
#[test]
fn the_commitment_the_other_proof_absorbs_is_the_proofs_own() {
    let c = Circuit::parse(TEXT).unwrap();
    let inst = Instance { circuit: &c, fixed: vec![(3, true)], claims: vec![] };
    let w = c.eval(&[false, true, true, true]);
    let p = Params::faest_128f();
    let late = |ch: &panzk_voleith::ro::Digest| -> Vec<(Lin, bool)> { forms(&ch[..]).into_iter().map(|l| { let v = l.eval(&w); (l, v) }).collect() };
    let lp = commit_linked(inst.clone(), &p, w.clone(), [8; 32]).unwrap();
    let digest = lp.commitment();
    // The other proof's output, which depends on this commitment.
    let ext: Vec<u8> = digest.iter().map(|b| b ^ 0x5a).collect();
    let (two_step, late2) = lp.finish(&ext, late).unwrap();
    let (one_step, late1) = prove_linked(inst.clone(), &p, w.clone(), [8; 32], &ext, late).unwrap();
    assert_eq!(two_step, one_step);
    assert_eq!(late1, late2);
    assert_eq!(linked_commitment(&inst, &p, &two_step).unwrap(), digest);
    assert_eq!(verify_linked(&inst, &p, &two_step, &ext, &late2), Ok(()));
}

#[test]
fn linked_commitment_rejects_malformed_proof_shapes_and_weak_params() {
    let c = Circuit::parse(TEXT).unwrap();
    let inst = Instance { circuit: &c, fixed: vec![(3, true)], claims: vec![] };
    let w = c.eval(&[false, true, true, true]);
    let p = Params::faest_128f();
    let late = |ch: &panzk_voleith::ro::Digest| -> Vec<(Lin, bool)> {
        forms(&ch[..]).into_iter().map(|l| (l.clone(), l.eval(&w))).collect()
    };
    let (proof, _) = prove_linked(inst.clone(), &p, w.clone(), [9; 32], b"ext", late).unwrap();

    // Truncated or extra corrections must be rejected before hashing into chall1.
    let mut bad_corr = proof.clone();
    bad_corr.msg1.corrections.pop();
    assert_eq!(linked_commitment(&inst, &p, &bad_corr), Err(panzk_voleith::VoleError::Shape("corrections")));
    assert_eq!(link_challenge(&inst, &p, &bad_corr, b"ext"), Err(panzk_voleith::VoleError::Shape("corrections")));

    // Wrong-length d or u_hash must be rejected before hashing into commitment_digest.
    let mut bad_d = proof.clone();
    bad_d.msg2.d.push(0);
    assert_eq!(linked_commitment(&inst, &p, &bad_d), Err(panzk_voleith::VoleError::Shape("d or u_hash")));

    let mut bad_u = proof.clone();
    bad_u.msg2.u_hash.pop();
    assert_eq!(linked_commitment(&inst, &p, &bad_u), Err(panzk_voleith::VoleError::Shape("d or u_hash")));

    // Non-canonical tail padding bits in `msg2.d` (`ell` is not a multiple of 64) must be rejected.
    let mut bad_pad = proof.clone();
    *bad_pad.msg2.d.last_mut().unwrap() |= 1u64 << 63;
    assert_eq!(linked_commitment(&inst, &p, &bad_pad), Err(panzk_voleith::VoleError::Shape("d or u_hash")));

    // Truncated openings must be rejected early.
    let mut bad_open = proof.clone();
    bad_open.openings.pop();
    assert_eq!(linked_commitment(&inst, &p, &bad_open), Err(panzk_voleith::VoleError::Shape("openings")));

    // Weak QROM parameters must be rejected by linked_commitment and check_linked.
    let mut weak_qrom = Params::qrom_s();
    weak_qrom.w_grind = 15;
    assert_eq!(linked_commitment(&inst, &weak_qrom, &proof), Err(panzk_voleith::VoleError::Params));
    assert_eq!(weak_qrom.check_linked(384), Err(panzk_voleith::VoleError::Params));
}
