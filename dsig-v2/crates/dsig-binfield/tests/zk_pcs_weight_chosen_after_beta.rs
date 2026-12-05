//! A forging prover against `zk_pcs`'s batching challenge.
//!
//! `zk_pcs::open` batches its linear queries `<M, T_j> = s_j` with a challenge `beta` into
//! `<M, T_0 + beta T_1> = s_0 + beta s_1`. If `beta` is drawn before the weights `T_j` are bound to
//! the transcript (as in the first version of the hiding commitment, which absorbed only the values
//! `s_j`), a prover holding `M` proves a false claim `<M, T_0> = s_0 + e` (`e != 0`):
//!
//! 1. fix `(T_0, s_0)` false and any value `s_1`;
//! 2. read `beta` from the transcript, which at that point depends only on the root and the values;
//! 3. solve one entry of `T_1` so that `<M, T_1> = s_1 + e / beta`; the batch error is then
//!    `e + beta (e / beta) = 0` (characteristic 2), the batched claim is true, and the honest
//!    opening algorithm produces a proof that verifies.
//!
//! The current binding absorbs every weight before `beta`, so step 3 changes `beta` and the opening
//! fails the BaseFold sumcheck. The control runs the same forger with `e = 0` and must verify, so a
//! rejection here comes from the binding and not from the forger's transcript plumbing.

use dsig_binfield::ext::BinExt;
use dsig_binfield::gf64::GF2_64;
use dsig_binfield::pcs::BinPcsError;
use dsig_binfield::transcript::BinTranscript;
use dsig_binfield::zk_pcs::{commit, open, verify, LinearQuery, ZkCommitment, ZkPcsParams};

const L: usize = 12;
const PROTOCOL: &[u8] = b"zkpcs-weight-after-beta";

fn sampler(seed: u64) -> impl FnMut() -> BinExt {
    let mut x = seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ 0x5a5a_5a5a_5a5a_5a5a;
    move || {
        BinExt(core::array::from_fn(|_| {
            x = x.wrapping_add(0x9e37_79b9_7f4a_7c15);
            let mut z = x;
            z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
            GF2_64(z ^ (z >> 31))
        }))
    }
}

fn dot(a: &[BinExt], b: &[BinExt]) -> BinExt {
    a.iter().zip(b).fold(BinExt::ZERO, |s, (&x, &y)| s ^ (x * y))
}

fn transcript(c: &ZkCommitment) -> BinTranscript {
    let mut t = BinTranscript::new(PROTOCOL);
    t.absorb_digest(b"root", &c.root);
    t
}

/// `beta` as the values-only binding draws it: everything absorbed before `beta` except the weights.
fn beta_without_weights(params: &ZkPcsParams, c: &ZkCommitment, values: &[BinExt]) -> BinExt {
    let mut t = transcript(c);
    t.absorb(b"zkpcs/params", &params.descriptor());
    t.absorb_digest(b"zkpcs/root", &c.root);
    t.absorb(b"zkpcs/num-queries", &(values.len() as u64).to_le_bytes());
    values.iter().for_each(|s| t.absorb_ext(b"zkpcs/value", &[*s]));
    t.challenge_ext()
}

/// Run the forger with error `e` on the first claim. Returns the claim it opened and the verdict.
fn forge(e: BinExt, seed: u64) -> (Vec<LinearQuery>, Vec<BinExt>, Result<(), BinPcsError>) {
    let params = ZkPcsParams::qrom_128(L).unwrap();
    let mut s = sampler(seed);
    let msg: Vec<BinExt> = (0..1 << L).map(|_| s()).collect();
    let (c, st) = commit(&params, &msg, sampler(seed ^ 0xc0ff_ee00));

    let t0: Vec<BinExt> = (0..1 << L).map(|_| s()).collect();
    let s0 = dot(&t0, &msg) ^ e;
    let s1 = s();
    let beta = beta_without_weights(&params, &c, &[s0, s1]);

    // Solve T_1[k] so that <M, T_1> = s_1 + e / beta.
    let mut t1: Vec<BinExt> = (0..1 << L).map(|_| s()).collect();
    let k = msg.iter().position(|&m| m != BinExt::ZERO).unwrap();
    let target = s1 ^ (e * beta.inverse());
    let fix = (target ^ dot(&t1, &msg)) * msg[k].inverse();
    t1[k] ^= fix;
    assert_eq!(dot(&t1, &msg), target);
    // At the forger's beta the batched claim is true.
    let batched_w: Vec<BinExt> = t0.iter().zip(&t1).map(|(&a, &b)| a ^ (beta * b)).collect();
    assert_eq!(dot(&batched_w, &msg), s0 ^ (beta * s1));

    let qs: Vec<LinearQuery> = vec![(t0, s0), (t1, s1)];
    let proof = open(st, &qs, &mut transcript(&c)).unwrap();
    let verdict = verify(&params, &c, &qs, &proof, &mut transcript(&c));
    (qs, msg, verdict)
}

#[test]
fn rejects_query_weight_solved_after_beta() {
    let (qs, msg, verdict) = forge(BinExt::ONE, 1);
    assert_ne!(dot(&qs[0].0, &msg), qs[0].1, "the first claim is false");
    assert_eq!(verdict, Err(BinPcsError::BaseFoldSumcheck));
}

#[test]
fn true_claims_through_the_same_forger_verify() {
    let (qs, msg, verdict) = forge(BinExt::ZERO, 2);
    for (w, v) in &qs {
        assert_eq!(dot(w, &msg), *v);
    }
    verdict.unwrap();
}
