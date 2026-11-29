use dsig_binfield::BinTranscript;
use dsig_field::rng::SplitMix64;

use crate::protocol::{Mode, prove_mode, verify_mode};
use crate::*;

pub(crate) fn random_cycles(params: &TwistParams, seed: u64) -> Vec<Cycle> {
    let mut rng = SplitMix64::new(seed);
    let mask = (1u64 << params.log_k) - 1;
    (0..1usize << params.log_t)
        .map(|_| Cycle { ra: (rng.next_u64() & mask) as u32, wa: (rng.next_u64() & mask) as u32, wv: rng.next_u64() })
        .collect()
}

pub(crate) fn random_init(params: &TwistParams, seed: u64) -> Init {
    let mut rng = SplitMix64::new(seed);
    Init::Image((0..1usize << params.log_k).map(|_| rng.next_u64()).collect())
}

pub(crate) fn shapes() -> Vec<TwistParams> {
    vec![
        TwistParams::new(4, 5, 4).unwrap(),
        TwistParams::new(4, 5, 2).unwrap(),
        TwistParams::new(6, 4, 1).unwrap(),
        TwistParams::with_digits(6, 5, vec![1, 3, 2]).unwrap(),
        TwistParams::new(3, 7, 3).unwrap(),
    ]
}

fn run(params: &TwistParams, init: &Init, w: &TwistWitness, mode: Mode) -> Result<Vec<ColumnClaim>, TwistError> {
    let (proof, claims) = prove_mode(params, init, w, &mut BinTranscript::new(b"test"), mode)?;
    let verified = verify_mode(params, init, &proof, &mut BinTranscript::new(b"test"), mode)?;
    assert_eq!(claims, verified, "prover and verifier derive the same claims");
    Ok(verified)
}

/// Accepted means: the verifier accepts and every claim it leaves holds on the committed columns.
pub(crate) fn accepted(params: &TwistParams, init: &Init, w: &TwistWitness, mode: Mode) -> bool {
    match run(params, init, w, mode) {
        Ok(claims) => claims.iter().all(|c| claim_holds(params, w, c)),
        Err(_) => false,
    }
}

#[test]
fn honest_traces_verify_and_their_claims_hold() {
    for (n, params) in shapes().into_iter().enumerate() {
        for init in [Init::Zero, random_init(&params, 7 + n as u64)] {
            let (w, _) = TwistWitness::execute(&params, &init, &random_cycles(&params, 100 + n as u64)).unwrap();
            let claims = run(&params, &init, &w, Mode::SOUND).unwrap();
            assert_eq!(claims.len(), 3 * params.d() + 2 * params.wide_columns().len() + 4);
            for claim in &claims {
                assert_eq!(claim.point.len(), params.column_vars(claim.column));
                assert!(claim_holds(&params, &w, claim), "{:?} on {params:?}", claim.column);
            }
        }
    }
}

#[test]
fn proof_bytes_round_trip() {
    let params = TwistParams::with_digits(6, 5, vec![1, 3, 2]).unwrap();
    let init = random_init(&params, 3);
    let (w, _) = TwistWitness::execute(&params, &init, &random_cycles(&params, 4)).unwrap();
    let (proof, _) = prove(&params, &init, &w, &mut BinTranscript::new(b"test")).unwrap();
    let bytes = proof.to_bytes();
    assert_eq!(TwistProof::from_bytes(&params, &bytes).unwrap(), proof);
    assert!(TwistProof::from_bytes(&params, &bytes[..bytes.len() - 40]).is_none());
    assert!(TwistProof::from_bytes(&params, &[&bytes[..], &[0u8; 40]].concat()).is_none());
}

#[test]
fn operations_lower_to_cycles() {
    let params = TwistParams::new(3, 2, 3).unwrap();
    let ops = [Op::Write(5, 11), Op::Read(5), Op::Write(5, 12), Op::Read(2)];
    let (w, mem) = TwistWitness::execute_ops(&params, &Init::Zero, &ops).unwrap();
    assert_eq!(w.rv, vec![0, 11, 11, 0]);
    assert_eq!(w.wv, vec![11, 11, 12, 0]);
    assert_eq!(w.inc, vec![11, 0, 11 ^ 12, 0]);
    assert_eq!(mem[5], 12);
    assert!(accepted(&params, &Init::Zero, &w, Mode::SOUND));
}
