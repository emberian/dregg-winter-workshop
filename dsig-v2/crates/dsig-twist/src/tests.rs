use dsig_binfield::BinTranscript;
use dsig_field::rng::SplitMix64;

use crate::protocol::{Mode, prove_mode, verify_mode};
use crate::reference::{Dense, reference_prove};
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
            assert_eq!(claims.len(), 3 * params.d() + 2 * params.wide_columns().len() + 2 * params.wide_bits().len() + 4);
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

const MODES: [Mode; 7] = [
    Mode::SOUND,
    Mode { drop_read: true, ..Mode::SOUND },
    Mode { drop_write: true, ..Mode::SOUND },
    Mode { free_init: true, ..Mode::SOUND },
    Mode { swap_lt: true, ..Mode::SOUND },
    Mode { drop_orth: true, ..Mode::SOUND },
    Mode { drop_link: true, ..Mode::SOUND },
];

/// The fast prover and the table-based transcription of the specification produce the same
/// proof, message for message, in the protocol and in every weakened variant.
#[test]
fn fast_prover_matches_the_reference_prover() {
    for (n, params) in shapes().into_iter().enumerate() {
        let init = random_init(&params, 40 + n as u64);
        let (w, _) = TwistWitness::execute(&params, &init, &random_cycles(&params, 50 + n as u64)).unwrap();
        let dense = Dense::from_witness(&params, &w);
        for mode in MODES {
            let (fast, fast_claims) = prove_mode(&params, &init, &w, &mut BinTranscript::new(b"test"), mode).unwrap();
            let (slow, slow_claims) = reference_prove(&params, &init, &dense, &mut BinTranscript::new(b"test"), mode);
            assert_eq!(fast, slow, "{params:?} {mode:?}");
            assert_eq!(fast_claims, slow_claims);
            assert!(slow_claims.iter().all(|c| dense.claim_holds(&params, c)));
        }
    }
}

// ---- Falsifiers. ----
//
// Each forgery below is a set of committed columns that is not a consistent trace. "Rejected"
// means no accepting run: the verifier refuses, or a claim it leaves is false on the columns
// (so the opening would fail). Each is paired with the one check whose removal lets it through.

fn weak_only(drop: Mode) -> impl Iterator<Item = Mode> {
    MODES.into_iter().filter(move |&m| m != Mode::SOUND && m != drop)
}

/// Both provers, on the columns as given, against the verifier in `mode`.
fn forgery_accepted(params: &TwistParams, init: &Init, w: &TwistWitness, mode: Mode) -> bool {
    let dense = Dense::from_witness(params, w);
    let (proof, _) = reference_prove(params, init, &dense, &mut BinTranscript::new(b"test"), mode);
    let by_reference = match verify_mode(params, init, &proof, &mut BinTranscript::new(b"test"), mode) {
        Ok(claims) => claims.iter().all(|c| dense.claim_holds(params, c)),
        Err(_) => false,
    };
    assert_eq!(by_reference, accepted(params, init, w, mode), "the two provers agree on acceptance");
    by_reference
}

fn regression_params() -> Vec<TwistParams> {
    vec![TwistParams::new(4, 4, 4).unwrap(), TwistParams::new(4, 4, 2).unwrap(), TwistParams::new(4, 4, 1).unwrap()]
}

#[test]
fn regression_stale_read() {
    for params in regression_params() {
        let init = random_init(&params, 1);
        let mut cycles = random_cycles(&params, 2);
        // Cycle 3 overwrites cell 9; cycle 6 reads it back.
        cycles[3] = Cycle { ra: 1, wa: 9, wv: 0xfeed };
        cycles[4].wa = 2;
        cycles[5].wa = 3;
        cycles[6].ra = 9;
        let (mut w, _) = TwistWitness::execute(&params, &init, &cycles).unwrap();
        assert_eq!(w.rv[6], 0xfeed);
        // The forged read returns what the cell held before the write.
        w.rv[6] = w.wv[3] ^ w.inc[3];
        assert!(!forgery_accepted(&params, &init, &w, Mode::SOUND));
        assert!(forgery_accepted(&params, &init, &w, Mode { drop_read: true, ..Mode::SOUND }));
        for other in weak_only(Mode { drop_read: true, ..Mode::SOUND }) {
            assert!(!forgery_accepted(&params, &init, &w, other), "{other:?} does not excuse a stale read");
        }
    }
}

#[test]
fn regression_write_to_the_wrong_cell() {
    for params in regression_params() {
        let init = random_init(&params, 3);
        let cycles = random_cycles(&params, 4);
        let (mut w, _) = TwistWitness::execute(&params, &init, &cycles).unwrap();
        // Cycle 5 claims to write `wv` to cell `wa`, but its increment is taken against a
        // different cell, so cell `wa` does not hold `wv` afterwards. Every later read and
        // increment is then recomputed on the memory the increments actually produce.
        let mut mem: Vec<u64> = (0..16).map(|k| init.cell(k)).collect();
        for j in 0..16 {
            w.rv[j] = mem[w.ra[j] as usize];
            let against = if j == 5 { (w.wa[j] as usize + 1) % 16 } else { w.wa[j] as usize };
            w.inc[j] = w.wv[j] ^ mem[against];
            mem[w.wa[j] as usize] ^= w.inc[j];
        }
        assert_ne!(mem[w.wa[5] as usize], w.wv[5]);
        assert!(!forgery_accepted(&params, &init, &w, Mode::SOUND));
        assert!(forgery_accepted(&params, &init, &w, Mode { drop_write: true, ..Mode::SOUND }));
        for other in weak_only(Mode { drop_write: true, ..Mode::SOUND }) {
            assert!(!forgery_accepted(&params, &init, &w, other), "{other:?} does not excuse a misplaced write");
        }
    }
}

#[test]
fn regression_forged_initial_memory() {
    for params in regression_params() {
        let init = random_init(&params, 5);
        let Init::Image(mut forged_image) = init.clone() else { unreachable!() };
        forged_image[7] ^= 1;
        let forged = Init::Image(forged_image);
        let mut cycles = random_cycles(&params, 6);
        cycles[0].ra = 7;
        // Cell 7 is also written: without a write there, dropping the read identity would leave
        // nothing that depends on the forged cell, and the other weakened variants would accept.
        cycles[1].wa = 7;
        // A trace that is consistent on the forged image, checked against the real one.
        let (w, _) = TwistWitness::execute(&params, &forged, &cycles).unwrap();
        let against = |mode: Mode| {
            let (proof, _) = prove_mode(&params, &forged, &w, &mut BinTranscript::new(b"test"), mode).unwrap();
            // The statement binds the image, so the prover that wants to be heard must run on
            // the verifier's transcript: try both the forged and the real statement.
            let (proof_real, _) = prove_mode(&params, &init, &w, &mut BinTranscript::new(b"test"), mode).unwrap();
            [proof, proof_real].iter().any(|p| match verify_mode(&params, &init, p, &mut BinTranscript::new(b"test"), mode) {
                Ok(claims) => claims.iter().all(|c| claim_holds(&params, &w, c)),
                Err(_) => false,
            })
        };
        assert!(!against(Mode::SOUND));
        // With the image's evaluation left to the prover, a prover that binds the real image in
        // the transcript but supplies the forged image's evaluation is accepted.
        let free = Mode { free_init: true, ..Mode::SOUND };
        let proof = forge_with_free_init(&params, &init, &forged, &w);
        let claims = verify_mode(&params, &init, &proof, &mut BinTranscript::new(b"test"), free).unwrap();
        assert!(claims.iter().all(|c| claim_holds(&params, &w, c)));
        for other in weak_only(free) {
            assert!(!against(other), "{other:?} does not excuse a forged image");
        }
    }
}

/// The `free_init` prover for a trace on `forged`, speaking to a verifier that holds `real`.
fn forge_with_free_init(params: &TwistParams, real: &Init, forged: &Init, w: &TwistWitness) -> TwistProof {
    crate::protocol::prove_with_statement(params, forged, real, w, &mut BinTranscript::new(b"test"), Mode { free_init: true, ..Mode::SOUND })
        .unwrap()
        .0
}

#[test]
fn regression_reordered_trace() {
    for params in regression_params() {
        let init = random_init(&params, 8);
        let (honest, _) = TwistWitness::execute(&params, &init, &random_cycles(&params, 9)).unwrap();
        // The same operations with the cycle order reversed.
        let rev = |v: &[u64]| v.iter().rev().copied().collect::<Vec<_>>();
        let rev_a = |v: &[u32]| v.iter().rev().copied().collect::<Vec<_>>();
        let w = TwistWitness { ra: rev_a(&honest.ra), rv: rev(&honest.rv), wa: rev_a(&honest.wa), wv: rev(&honest.wv), inc: rev(&honest.inc) };
        assert!(!forgery_accepted(&params, &init, &w, Mode::SOUND));
        assert!(forgery_accepted(&params, &init, &w, Mode { swap_lt: true, ..Mode::SOUND }));
        for other in weak_only(Mode { swap_lt: true, ..Mode::SOUND }) {
            assert!(!forgery_accepted(&params, &init, &w, other), "{other:?} does not excuse a reordered trace");
        }
    }
}

/// A read-address digit column with three ones in one cycle, at `own ^ 1`, `own ^ 2`, `own ^ 3`:
/// the "read" returns the XOR of three cells, none of them the addressed one. The column sums to
/// one in characteristic 2 and the XOR of its indices is the address, so it passes the sum-is-one
/// and link identities; only orthogonality stops it.
#[test]
fn regression_address_column_of_weight_three() {
    for params in [TwistParams::new(4, 4, 2).unwrap(), TwistParams::new(4, 4, 1).unwrap(), TwistParams::with_digits(4, 4, vec![1, 3]).unwrap()] {
        let init = random_init(&params, 10);
        let (w, _) = TwistWitness::execute(&params, &init, &random_cycles(&params, 11)).unwrap();
        let mut dense = Dense::from_witness(&params, &w);
        let i = (0..params.d()).find(|&i| params.is_wide(i)).unwrap();
        let (c, off, j) = (params.digits[i], params.digit_offset(i), 6usize);
        assert!(c >= 2);
        let own = params.digit_of(i, w.ra[j]);
        let mut mem: Vec<u64> = (0..16).map(|k| init.cell(k)).collect();
        for n in 0..j {
            mem[w.wa[n] as usize] = w.wv[n];
        }
        let cell = |digit: usize| (w.ra[j] as usize & !(((1 << c) - 1) << off)) | (digit << off);
        dense.ra[i][own + (j << c)] = false;
        dense.rv[j] ^= mem[cell(own)];
        for digit in [own ^ 1, own ^ 2, own ^ 3] {
            dense.ra[i][digit + (j << c)] = true;
            dense.rv[j] ^= mem[cell(digit)];
        }
        let run = |mode: Mode| {
            let (proof, _) = reference_prove(&params, &init, &dense, &mut BinTranscript::new(b"test"), mode);
            match verify_mode(&params, &init, &proof, &mut BinTranscript::new(b"test"), mode) {
                Ok(claims) => claims.iter().all(|c| dense.claim_holds(&params, c)),
                Err(_) => false,
            }
        };
        assert!(!run(Mode::SOUND));
        assert!(run(Mode { drop_orth: true, ..Mode::SOUND }));
        for other in weak_only(Mode { drop_orth: true, ..Mode::SOUND }) {
            assert!(!run(other), "{other:?} does not excuse a column of weight three");
        }
    }
}

/// One-hot columns that encode one address while the binary address bit columns name another:
/// the memory trace is consistent under the one-hot addressing, so only the link identity can
/// catch it.
#[test]
fn regression_one_hot_disagrees_with_the_binary_address() {
    for params in [TwistParams::new(4, 4, 2).unwrap(), TwistParams::with_digits(4, 4, vec![1, 3]).unwrap()] {
        let init = random_init(&params, 14);
        let (w, _) = TwistWitness::execute(&params, &init, &random_cycles(&params, 15)).unwrap();
        for write in [false, true] {
            let mut dense = Dense::from_witness(&params, &w);
            let b = params.wide_bits()[1];
            let bits = if write { &mut dense.wa_bits } else { &mut dense.ra_bits };
            bits[b][9] = !bits[b][9];
            let run = |mode: Mode| {
                let (proof, _) = reference_prove(&params, &init, &dense, &mut BinTranscript::new(b"test"), mode);
                match verify_mode(&params, &init, &proof, &mut BinTranscript::new(b"test"), mode) {
                    Ok(claims) => claims.iter().all(|c| dense.claim_holds(&params, c)),
                    Err(_) => false,
                }
            };
            assert!(!run(Mode::SOUND));
            assert!(run(Mode { drop_link: true, ..Mode::SOUND }));
            for other in weak_only(Mode { drop_link: true, ..Mode::SOUND }) {
                assert!(!run(other), "{other:?} does not excuse a one-hot column that disagrees with the address");
            }
        }
    }
}

/// Every element of an honest proof is bound: changing any one of them is rejected.
#[test]
fn regression_every_proof_element_is_bound() {
    let params = TwistParams::with_digits(5, 4, vec![2, 1, 2]).unwrap();
    let init = random_init(&params, 12);
    let (w, _) = TwistWitness::execute(&params, &init, &random_cycles(&params, 13)).unwrap();
    let (proof, _) = prove(&params, &init, &w, &mut BinTranscript::new(b"test")).unwrap();
    let bytes = proof.to_bytes();
    for element in 0..bytes.len() / 40 {
        let mut bad = bytes.clone();
        bad[40 * element + (element % 40)] ^= 1 << (element % 8);
        let tampered = TwistProof::from_bytes(&params, &bad).unwrap();
        let ok = match verify(&params, &init, &tampered, &mut BinTranscript::new(b"test")) {
            Ok(claims) => claims.iter().all(|c| claim_holds(&params, &w, c)),
            Err(_) => false,
        };
        assert!(!ok, "element {element} of the proof is not bound");
    }
}

// ---- One address per cycle (`TwistParams::shared`). ----

pub(crate) fn shared_shapes() -> Vec<TwistParams> {
    shapes().into_iter().map(TwistParams::with_shared_address).collect()
}

/// Random loads and stores, about half of each, over the whole memory.
pub(crate) fn random_ops(params: &TwistParams, seed: u64) -> Vec<Op> {
    let mut rng = SplitMix64::new(seed);
    let mask = (1u64 << params.log_k) - 1;
    (0..1usize << params.log_t)
        .map(|_| {
            let (a, v) = ((rng.next_u64() & mask) as u32, rng.next_u64());
            if v & 1 == 0 { Op::Read(a) } else { Op::Write(a, v) }
        })
        .collect()
}

#[test]
fn shared_params_commit_the_read_digits_and_the_increments() {
    let two = TwistParams::new(20, 18, 5).unwrap();
    let one = two.clone().with_shared_address();
    assert_eq!(two.bits_per_cycle(), 392);
    assert_eq!(one.bits_per_cycle(), 5 * 16 + 64);
    assert_eq!(one.columns(), [ColumnId::Ra(0), ColumnId::Ra(1), ColumnId::Ra(2), ColumnId::Ra(3), ColumnId::Ra(4), ColumnId::Inc]);
    assert_eq!(one.external_columns().len(), 1 + 20);
    assert!(one.external_columns().iter().all(|&c| !one.is_committed(c)));
    assert_ne!(one.descriptor(), two.descriptor());
    // A cycle that writes a cell other than the one it reads has no place in a shared trace.
    let small = TwistParams::new(3, 2, 3).unwrap().with_shared_address();
    let cycles = [Cycle { ra: 1, wa: 2, wv: 5 }; 4];
    assert_eq!(TwistWitness::execute(&small, &Init::Zero, &cycles).err(), Some(TwistError::Address));
}

#[test]
fn shared_traces_verify_and_their_claims_hold() {
    for (n, params) in shared_shapes().into_iter().enumerate() {
        for init in [Init::Zero, random_init(&params, 7 + n as u64)] {
            let (w, _) = TwistWitness::execute_ops(&params, &init, &random_ops(&params, 100 + n as u64)).unwrap();
            let claims = run(&params, &init, &w, Mode::SOUND).unwrap();
            assert_eq!(claims.len(), 2 * params.d() + 2 * params.wide_columns().len() + params.wide_bits().len() + 2);
            let external: Vec<_> = claims.iter().filter(|c| !params.is_committed(c.column)).map(|c| c.column).collect();
            assert_eq!(external.len(), params.external_columns().len(), "one claim per external column");
            for claim in &claims {
                assert_eq!(claim.point.len(), params.column_vars(claim.column));
                assert!(claim_holds(&params, &w, claim), "{:?} on {params:?}", claim.column);
            }
        }
    }
}

#[test]
fn shared_fast_prover_matches_the_reference_prover() {
    for (n, params) in shared_shapes().into_iter().enumerate() {
        let init = random_init(&params, 40 + n as u64);
        let (w, _) = TwistWitness::execute_ops(&params, &init, &random_ops(&params, 50 + n as u64)).unwrap();
        let dense = Dense::from_witness(&params, &w);
        for mode in MODES {
            let (fast, fast_claims) = prove_mode(&params, &init, &w, &mut BinTranscript::new(b"test"), mode).unwrap();
            let (slow, slow_claims) = reference_prove(&params, &init, &dense, &mut BinTranscript::new(b"test"), mode);
            assert_eq!(fast, slow, "{params:?} {mode:?}");
            assert_eq!(fast_claims, slow_claims);
            assert!(slow_claims.iter().all(|c| dense.claim_holds(&params, c)));
        }
    }
}

fn shared_regression_params() -> Vec<TwistParams> {
    regression_params().into_iter().map(TwistParams::with_shared_address).collect()
}

/// A store, two unrelated accesses, then a load of the stored cell that returns what the cell
/// held before the store. The read value is not committed: it is the claim the consumer gets,
/// and the forged load is the consumer's column.
#[test]
fn shared_regression_stale_read() {
    for params in shared_regression_params() {
        let init = random_init(&params, 1);
        let mut ops = random_ops(&params, 2);
        ops[3] = Op::Write(9, 0xfeed);
        ops[4] = Op::Read(2);
        ops[5] = Op::Write(3, 0xbeef);
        ops[6] = Op::Read(9);
        let (mut w, _) = TwistWitness::execute_ops(&params, &init, &ops).unwrap();
        assert_eq!(w.rv[6], 0xfeed);
        w.rv[6] = w.rv[3];
        assert_ne!(w.rv[6], 0xfeed);
        assert!(!forgery_accepted(&params, &init, &w, Mode::SOUND));
        assert!(forgery_accepted(&params, &init, &w, Mode { drop_read: true, ..Mode::SOUND }));
        for other in weak_only(Mode { drop_read: true, ..Mode::SOUND }) {
            assert!(!forgery_accepted(&params, &init, &w, other), "{other:?} does not excuse a stale read");
        }
    }
}

/// The increments of a shared trace in reverse order: each store lands, but at the wrong time.
/// With one address per cycle the read identity is the only memory identity, so dropping it
/// excuses this trace too.
#[test]
fn shared_regression_reordered_increments() {
    for params in shared_regression_params() {
        let init = random_init(&params, 8);
        let (honest, _) = TwistWitness::execute_ops(&params, &init, &random_ops(&params, 9)).unwrap();
        let rev = |v: &[u64]| v.iter().rev().copied().collect::<Vec<_>>();
        let rev_a = |v: &[u32]| v.iter().rev().copied().collect::<Vec<_>>();
        let w = TwistWitness { ra: rev_a(&honest.ra), rv: rev(&honest.rv), wa: rev_a(&honest.wa), wv: rev(&honest.wv), inc: rev(&honest.inc) };
        assert!(!forgery_accepted(&params, &init, &w, Mode::SOUND));
        assert!(forgery_accepted(&params, &init, &w, Mode { swap_lt: true, ..Mode::SOUND }));
        assert!(forgery_accepted(&params, &init, &w, Mode { drop_read: true, ..Mode::SOUND }));
        for other in weak_only(Mode { swap_lt: true, ..Mode::SOUND }).filter(|m| !m.drop_read) {
            assert!(!forgery_accepted(&params, &init, &w, other), "{other:?} does not excuse a reordered trace");
        }
    }
}

/// A load whose address digit has three ones (as in [`regression_address_column_of_weight_three`]):
/// with one address per cycle the column is also the write address, so the cycle is a load
/// (`inc = 0`) and its write moves nothing; only orthogonality stops the read.
#[test]
fn shared_regression_address_column_of_weight_three() {
    for params in [TwistParams::new(4, 4, 2).unwrap(), TwistParams::with_digits(4, 4, vec![1, 3]).unwrap()] {
        let params = params.with_shared_address();
        let init = random_init(&params, 10);
        let mut ops = random_ops(&params, 11);
        let j = 6usize;
        ops[j] = Op::Read(0b1010);
        let (w, _) = TwistWitness::execute_ops(&params, &init, &ops).unwrap();
        assert_eq!(w.inc[j], 0);
        let mut dense = Dense::from_witness(&params, &w);
        let i = (0..params.d()).find(|&i| params.is_wide(i)).unwrap();
        let (c, off) = (params.digits[i], params.digit_offset(i));
        let own = params.digit_of(i, w.ra[j]);
        let mut mem: Vec<u64> = (0..16).map(|k| init.cell(k)).collect();
        for n in 0..j {
            mem[w.ra[n] as usize] ^= w.inc[n];
        }
        let cell = |digit: usize| (w.ra[j] as usize & !(((1 << c) - 1) << off)) | (digit << off);
        dense.ra[i][own + (j << c)] = false;
        dense.rv[j] ^= mem[cell(own)];
        for digit in [own ^ 1, own ^ 2, own ^ 3] {
            dense.ra[i][digit + (j << c)] = true;
            dense.rv[j] ^= mem[cell(digit)];
        }
        let run = |mode: Mode| {
            let (proof, _) = reference_prove(&params, &init, &dense, &mut BinTranscript::new(b"test"), mode);
            match verify_mode(&params, &init, &proof, &mut BinTranscript::new(b"test"), mode) {
                Ok(claims) => claims.iter().all(|c| dense.claim_holds(&params, c)),
                Err(_) => false,
            }
        };
        assert!(!run(Mode::SOUND));
        assert!(run(Mode { drop_orth: true, ..Mode::SOUND }));
        for other in weak_only(Mode { drop_orth: true, ..Mode::SOUND }) {
            assert!(!run(other), "{other:?} does not excuse a column of weight three");
        }
    }
}

/// The consumer's binary address disagrees with the one-hot digits: the address bits are
/// external claims, and the link identity is what ties them to the digits.
#[test]
fn shared_regression_one_hot_disagrees_with_the_binary_address() {
    for params in [TwistParams::new(4, 4, 2).unwrap(), TwistParams::with_digits(4, 4, vec![1, 3]).unwrap()] {
        let params = params.with_shared_address();
        let init = random_init(&params, 14);
        let (w, _) = TwistWitness::execute_ops(&params, &init, &random_ops(&params, 15)).unwrap();
        let mut dense = Dense::from_witness(&params, &w);
        let b = params.wide_bits()[1];
        dense.ra_bits[b][9] = !dense.ra_bits[b][9];
        let run = |mode: Mode| {
            let (proof, _) = reference_prove(&params, &init, &dense, &mut BinTranscript::new(b"test"), mode);
            match verify_mode(&params, &init, &proof, &mut BinTranscript::new(b"test"), mode) {
                Ok(claims) => claims.iter().all(|c| dense.claim_holds(&params, c)),
                Err(_) => false,
            }
        };
        assert!(!run(Mode::SOUND));
        assert!(run(Mode { drop_link: true, ..Mode::SOUND }));
        for other in weak_only(Mode { drop_link: true, ..Mode::SOUND }) {
            assert!(!run(other), "{other:?} does not excuse a one-hot column that disagrees with the address");
        }
    }
}

#[test]
fn shared_proof_elements_are_bound_and_round_trip() {
    let params = TwistParams::with_digits(5, 4, vec![2, 1, 2]).unwrap().with_shared_address();
    let init = random_init(&params, 12);
    let (w, _) = TwistWitness::execute_ops(&params, &init, &random_ops(&params, 13)).unwrap();
    let (proof, _) = prove(&params, &init, &w, &mut BinTranscript::new(b"test")).unwrap();
    let bytes = proof.to_bytes();
    assert_eq!(TwistProof::from_bytes(&params, &bytes).unwrap(), proof);
    assert_eq!(proof.payload_field_count(), Some(bytes.len() / 40));
    assert_eq!(crate::protocol::hidden_sends(&params), bytes.len() / 40);
    assert!(TwistProof::from_bytes(&TwistParams { shared: false, ..params.clone() }, &bytes).is_none());
    for element in 0..bytes.len() / 40 {
        let mut bad = bytes.clone();
        bad[40 * element + (element % 40)] ^= 1 << (element % 8);
        let tampered = TwistProof::from_bytes(&params, &bad).unwrap();
        let ok = match verify(&params, &init, &tampered, &mut BinTranscript::new(b"test")) {
            Ok(claims) => claims.iter().all(|c| claim_holds(&params, &w, c)),
            Err(_) => false,
        };
        assert!(!ok, "element {element} of the proof is not bound");
    }
}

// ---- The committed instantiation. ----

mod committed {
    use dsig_binfield::pcs::BinTarget;
    use dsig_binfield::poly::mle_eval_bits;

    use super::*;
    use crate::layout::{CommittedError, Layout, commit, prove_committed, verify_committed};

    #[test]
    fn layout_places_every_column_on_an_aligned_subcube() {
        for params in shapes() {
            let layout = Layout::new(&params);
            let (w, _) = TwistWitness::execute(&params, &Init::Zero, &random_cycles(&params, 21)).unwrap();
            let table = layout.table(&params, &w).unwrap();
            let mut covered = 0usize;
            for &(_, offset, vars) in &layout.slots {
                assert_eq!(offset % (1 << vars), 0);
                assert_eq!(offset, covered, "columns tile the table without gaps or overlap");
                covered += 1 << vars;
            }
            assert!(covered <= 1 << layout.bit_vars);
            // A column claim and its table claim are the same statement.
            let (_, claims) = prove(&params, &Init::Zero, &w, &mut BinTranscript::new(b"test")).unwrap();
            for claim in &claims {
                let (point, value) = layout.table_claim(claim);
                assert_eq!(mle_eval_bits(&table, &point), value, "{:?}", claim.column);
            }
        }
    }

    /// One address per cycle: only the read digits and the increments are committed; the read
    /// values and address bits come back as external claims, which hold on the trace. A stale
    /// load has the same commitment as the honest trace (no read value is committed), and the
    /// Twist verifier refuses the honest prover code's proof of it.
    #[test]
    fn shared_committed_trace_round_trips_and_hands_back_external_claims() {
        let params = TwistParams::with_digits(6, 6, vec![1, 3, 2]).unwrap().with_shared_address();
        let init = random_init(&params, 22);
        let (w, _) = TwistWitness::execute_ops(&params, &init, &random_ops(&params, 23)).unwrap();
        let layout = Layout::new(&params);
        let mut placed: Vec<ColumnId> = layout.slots.iter().map(|s| s.0).collect();
        placed.sort();
        let mut columns = params.columns();
        columns.sort();
        assert_eq!(placed, columns);
        let target = BinTarget::Everyday80;
        let dest = dsig_binfield::Destination::Offchain;
        let committed = commit(&params, &w, target, dest).unwrap();
        let (proof, external) = prove_committed(&params, &init, &w, &committed).unwrap();
        let mut kinds: Vec<ColumnId> = external.iter().map(|c| c.column).collect();
        kinds.sort();
        let mut expected = params.external_columns();
        expected.sort();
        assert_eq!(kinds, expected);
        assert!(external.iter().all(|c| claim_holds(&params, &w, c)));
        assert_eq!(verify_committed(&params, &init, committed.commitment(), &proof, target, dest).unwrap(), external);

        let j = (40..64).find(|&j| w.inc[j] == 0).expect("a load");
        let mut stale = w.clone();
        stale.rv[j] ^= 0x10;
        assert_eq!(commit(&params, &stale, target, dest).unwrap().commitment(), committed.commitment());
        let (stale_proof, _) = prove_committed(&params, &init, &stale, &committed).unwrap();
        assert!(matches!(
            verify_committed(&params, &init, committed.commitment(), &stale_proof, target, dest),
            Err(CommittedError::Twist(_))
        ));
    }

    #[test]
    fn committed_trace_round_trips_and_rejects_a_forged_column() {
        let params = TwistParams::with_digits(6, 6, vec![1, 3, 2]).unwrap();
        let init = random_init(&params, 22);
        let (w, _) = TwistWitness::execute(&params, &init, &random_cycles(&params, 23)).unwrap();
        let target = BinTarget::Everyday80;
        let committed = commit(&params, &w, target, dsig_binfield::Destination::Offchain).unwrap();
        let (proof, external) = prove_committed(&params, &init, &w, &committed).unwrap();
        assert!(external.is_empty(), "two addresses per cycle commit every column");
        let external = verify_committed(&params, &init, committed.commitment(), &proof, target, dsig_binfield::Destination::Offchain).unwrap();
        assert!(external.is_empty());

        // The same proof against a commitment to different columns.
        let mut other = w.clone();
        other.rv[9] ^= 1;
        let other_commitment = commit(&params, &other, target, dsig_binfield::Destination::Offchain).unwrap();
        assert!(verify_committed(&params, &init, other_commitment.commitment(), &proof, target, dsig_binfield::Destination::Offchain).is_err());

        // A stale read, committed as such and proved by the honest prover code: the Twist
        // verifier itself refuses.
        let mut stale = w.clone();
        stale.rv[40] ^= 0x10;
        let stale_commitment = commit(&params, &stale, target, dsig_binfield::Destination::Offchain).unwrap();
        let (stale_proof, _) = prove_committed(&params, &init, &stale, &stale_commitment).unwrap();
        assert!(matches!(
            verify_committed(&params, &init, stale_commitment.commitment(), &stale_proof, target, dsig_binfield::Destination::Offchain),
            Err(CommittedError::Twist(_))
        ));

        // A different consistent trace, proved on the transcript of this commitment: the Twist
        // verifier accepts it (the trace is consistent), so only the opening, which must show
        // the claims hold on the committed table, can refuse it.
        let (other_w, _) = TwistWitness::execute(&params, &init, &random_cycles(&params, 99)).unwrap();
        assert_ne!(other_w, w);
        let other_committed = commit(&params, &other_w, target, dsig_binfield::Destination::Offchain).unwrap();
        let mut t = crate::layout::transcript(committed.commitment());
        let (twist, claims) = prove(&params, &init, &other_w, &mut t).unwrap();
        let opening = other_committed.open(&claims, &mut t).unwrap();
        let forged = crate::layout::CommittedProof { twist, opening };
        let mut t = crate::layout::transcript(committed.commitment());
        assert!(verify(&params, &init, &forged.twist, &mut t).is_ok(), "the Twist part alone accepts");
        assert!(matches!(
            verify_committed(&params, &init, committed.commitment(), &forged, target, dsig_binfield::Destination::Offchain),
            Err(CommittedError::Pcs(_))
        ));
    }
}

/// Pins the transcript and message format: a change here changes every proof.
#[test]
fn proof_bytes_are_pinned() {
    let params = TwistParams::with_digits(5, 4, vec![2, 1, 2]).unwrap();
    let init = random_init(&params, 12);
    let (w, _) = TwistWitness::execute(&params, &init, &random_cycles(&params, 13)).unwrap();
    let (proof, _) = prove(&params, &init, &w, &mut BinTranscript::new(b"test")).unwrap();
    // FNV-1a over the proof bytes.
    let digest = proof.to_bytes().iter().fold(0xcbf2_9ce4_8422_2325u64, |h, &b| (h ^ b as u64).wrapping_mul(0x0000_0100_0000_01b3));
    assert_eq!(digest, PINNED_PROOF_DIGEST, "digest {digest:#018x}");
}

// BEGIN generated by kat.rs: pinned-digest (DSIG_WRITE_TWIST_KAT=1)
const PINNED_PROOF_DIGEST: u64 = 0xa878_bf17_14fe_b2f9;
// END generated by kat.rs: pinned-digest

/// Deterministic KAT locking `protocol::verify_mode` (`Mode::SOUND`) and `claim_holds` to
/// `Dsig.Piop.Twist.Kat` in `lean/Dsig/Piop/TwistEndToEndChar2.lean` on both the honest
/// transcript and mutated transcripts (`MainSumcheck`, `CycleSumcheck`, `LaneSumcheck`,
/// tampered round message through `interpolate_at`, and stale-read column witness).
#[test]
fn lean_accepts_rs_kat_matches_verify_mode() {
    let params = TwistParams::new(2, 2, 2).unwrap();
    let init = Init::Image(vec![3, 10, 0, 7]);
    let ops = [Op::Write(2, 13), Op::Read(2), Op::Write(0, 5), Op::Read(0)];
    let (w, _) = TwistWitness::execute_ops(&params, &init, &ops).unwrap();
    assert_eq!(w.ra, vec![2, 2, 0, 0]);
    assert_eq!(w.wa, vec![2, 2, 0, 0]);
    assert_eq!(w.rv, vec![0, 13, 3, 5]);
    assert_eq!(w.wv, vec![13, 13, 5, 5]);
    assert_eq!(w.inc, vec![13, 0, 6, 0]);

    let (proof, claims) = prove_mode(&params, &init, &w, &mut BinTranscript::new(b"lean-kat"), Mode::SOUND).unwrap();
    // BEGIN generated by kat.rs: lean-kat (DSIG_WRITE_TWIST_KAT=1)
    assert_eq!(
        proof.val_eval,
        dsig_binfield::BinExt([
            dsig_binfield::GF2_64(0x642e5fc68d7e294a),
            dsig_binfield::GF2_64(0x4654743043507b60),
            dsig_binfield::GF2_64(0x50adcb647c97dd71),
            dsig_binfield::GF2_64(0x524eafcd4a7eac29),
            dsig_binfield::GF2_64(0xabc22f74a9be5f2b),
        ])
    );
    assert_eq!(
        proof.inc_eval2,
        dsig_binfield::BinExt([
            dsig_binfield::GF2_64(0x06b59dfdf00cb0a2),
            dsig_binfield::GF2_64(0xb5f8aaf8c970d996),
            dsig_binfield::GF2_64(0x7da6ddc01ea4594e),
            dsig_binfield::GF2_64(0xf1c1b9908873408f),
            dsig_binfield::GF2_64(0x4965d1a71403d426),
        ])
    );
    // END generated by kat.rs: lean-kat
    let verified = verify_mode(&params, &init, &proof, &mut BinTranscript::new(b"lean-kat"), Mode::SOUND).unwrap();
    assert_eq!(claims, verified);
    assert!(verified.iter().all(|c| claim_holds(&params, &w, c)));

    let mut mut_val = proof.clone();
    mut_val.val_eval += dsig_binfield::BinExt::ONE;
    assert_eq!(
        verify_mode(&params, &init, &mut_val, &mut BinTranscript::new(b"lean-kat"), Mode::SOUND),
        Err(TwistError::MainSumcheck)
    );

    let mut mut_inc = proof.clone();
    mut_inc.inc_eval2 += dsig_binfield::BinExt::ONE;
    assert_eq!(
        verify_mode(&params, &init, &mut_inc, &mut BinTranscript::new(b"lean-kat"), Mode::SOUND),
        Err(TwistError::CycleSumcheck)
    );

    let mut mut_lane = proof.clone();
    mut_lane.lane_evals[0] += dsig_binfield::BinExt::ONE;
    assert_eq!(
        verify_mode(&params, &init, &mut_lane, &mut BinTranscript::new(b"lean-kat"), Mode::SOUND),
        Err(TwistError::LaneSumcheck)
    );

    let mut mut_round = proof.clone();
    mut_round.main_rounds[0][0] += dsig_binfield::BinExt::ONE;
    assert_eq!(
        verify_mode(&params, &init, &mut_round, &mut BinTranscript::new(b"lean-kat"), Mode::SOUND),
        Err(TwistError::MainSumcheck)
    );

    let mut stale_w = w.clone();
    stale_w.rv[3] = 3;
    assert!(!verified.iter().all(|c| claim_holds(&params, &stale_w, c)));
}

/// The memory-root wire: tag byte then the digest, both widths round-trip, and a wrong length or
/// an unknown tag is refused.
#[test]
fn umem_root_wire_round_trips_and_refuses() {
    let wide = UmemRoot::D48([7; dsig_binfield::BIN_DIGEST_BYTES]);
    let narrow = UmemRoot::D32([9; 32]);
    for root in [wide, narrow] {
        let bytes = root.to_bytes();
        assert_eq!(bytes.len(), dsig_binfield::wire::COUNT_BYTES + root.as_bytes().len());
        assert_eq!(bytes.len() % 8, 0, "whole-word wire encoding");
        assert_eq!(u64::from_le_bytes(bytes[..8].try_into().unwrap()) as usize, root.as_bytes().len());
        assert_eq!(UmemRoot::from_bytes(&bytes), Some(root));
        assert_eq!(UmemRoot::from_bytes(&bytes[..bytes.len() - 1]), None);
        assert_eq!(UmemRoot::from_bytes(&[&bytes[..], &[0]].concat()), None);
        let mut bad_tag = bytes.clone();
        bad_tag[0] = 0;
        assert_eq!(UmemRoot::from_bytes(&bad_tag), None);
        let mut legacy_50 = bytes.clone();
        legacy_50[0] = 50;
        assert_eq!(UmemRoot::from_bytes(&legacy_50), None);
        let mut high_flag_byte = bytes;
        high_flag_byte[1] = 1;
        assert_eq!(UmemRoot::from_bytes(&high_flag_byte), None);
    }
    let boundary = UmemBoundary { init_root: wide, final_root: narrow };
    let bytes = boundary.to_bytes();
    assert_eq!(UmemBoundary::from_bytes(&bytes), Some(boundary));
    assert_eq!(UmemBoundary::from_bytes(&bytes[..bytes.len() - 1]), None);
    let swapped = UmemBoundary { init_root: narrow, final_root: wide };
    assert_eq!(UmemBoundary::from_bytes(&swapped.to_bytes()), Some(swapped));
}
