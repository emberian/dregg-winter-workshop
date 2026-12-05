//! The Libra mask of `dsig_piop::zk` is opened as one `E` value `g_i(r_i)` per sumcheck round.

mod common;

use common::*;
use dsig_field::rng::XofRng;
use dsig_field::{Ext5, Transcript};
use dsig_piop::zk::MaskedSumcheckProof;
use dsig_piop::{ZkPiopProof, prove_zk, verify_zk_closed};

fn sumchecks(p: &ZkPiopProof) -> Vec<&MaskedSumcheckProof> {
    let mut out: Vec<&MaskedSumcheckProof> = p.zerochecks.iter().map(|z| &z.sumcheck).collect();
    out.extend(p.inv_checks.iter().map(|ic| &ic.sumcheck));
    out.extend(p.channel_check.iter().map(|cc| &cc.sumcheck));
    out
}

fn sumchecks_mut(p: &mut ZkPiopProof) -> Vec<&mut MaskedSumcheckProof> {
    let mut out: Vec<&mut MaskedSumcheckProof> = p.zerochecks.iter_mut().map(|z| &mut z.sumcheck).collect();
    out.extend(p.inv_checks.iter_mut().map(|ic| &mut ic.sumcheck));
    out.extend(p.channel_check.iter_mut().map(|cc| &mut cc.sumcheck));
    out
}

fn honest() -> (dsig_piop::PiopDescriptor, ZkPiopProof) {
    let desc = load(KRIPKE_BOX_CBOR, KRIPKE_BOX_PIN);
    let proof = {
        let w = box_witness(&desc, &BOX_EDGES, &[0, 4, 9]);
        let mut rng = XofRng::from_seed([0x4c; 32]);
        prove_zk(&w, &mut rng, &mut Transcript::new(PROTOCOL)).unwrap().0
    };
    (desc, proof)
}

fn verifies(desc: &dsig_piop::PiopDescriptor, proof: &ZkPiopProof) -> bool {
    let w = box_witness(desc, &BOX_EDGES, &[0, 4, 9]);
    verify_zk_closed(&w.public_inputs(), proof, &mut Transcript::new(PROTOCOL)).is_ok()
}

#[test]
fn honest_proof_verifies_with_one_libra_value_per_round() {
    let (desc, proof) = honest();
    assert!(verifies(&desc, &proof));
    let scs = sumchecks(&proof);
    assert!(proof.channel_check.is_some() && !proof.zerochecks.is_empty() && !proof.inv_checks.is_empty());
    let mut total_rounds = 0;
    for sc in &scs {
        assert_eq!(sc.mask_evals.len(), sc.rounds.len());
        total_rounds += sc.rounds.len();
    }

    // `to_bytes` carries exactly `4 + 40 * rounds` bytes of Libra values per sumcheck.
    let mut stripped = proof.clone();
    for sc in sumchecks_mut(&mut stripped) {
        sc.mask_evals.clear();
    }
    assert_eq!(proof.to_bytes().len() - stripped.to_bytes().len(), 40 * total_rounds);
}

#[test]
fn tampered_libra_value_is_rejected() {
    let (desc, proof) = honest();
    let n = sumchecks(&proof).len();
    for s in 0..n {
        let mut bad = proof.clone();
        sumchecks_mut(&mut bad)[s].mask_evals[0] += Ext5::ONE;
        assert!(!verifies(&desc, &bad), "single value bump in sumcheck {s}");

        // Same `sum_i g_i(r_i)`, so the reduced sumcheck claim is unchanged.
        let mut swapped = proof.clone();
        let delta = Ext5::from_u64(12345);
        let sc = &mut sumchecks_mut(&mut swapped)[s];
        sc.mask_evals[0] += delta;
        sc.mask_evals[1] -= delta;
        assert!(!verifies(&desc, &swapped), "sum-preserving shift in sumcheck {s}");
    }

    let mut extra = proof.clone();
    sumchecks_mut(&mut extra)[0].mask_evals.push(Ext5::ZERO);
    assert!(!verifies(&desc, &extra));
}
