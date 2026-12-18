//! Measure the producer's advice replay separately from deferred verification.
//! Run with DSIG_THREADS=2 cargo run --offline --locked -j2 --profile test
//! -p panzk-zkvm --example profile_sem_deferred. All inputs are small local
//! fixtures. The opening is checked eagerly before testing either deferred mode.
use dsig_binfield::{
    BinTarget, BinZkProfile,
    pcs::{BinPcsParams, OpeningEncoding},
};
use dsig_slab::carried_public::CarriedMatrixAccumulator;
use panzk_zkvm::sem_vm::{
    CondSClkEnvelope, SemOutcome, SemVmBinPcsProof, SemVmProgram, SemVmZkProof,
    binpcs_opening_stmt_digest,
    SemBinPcsPolicy, SemHidingPolicy, SemProveOptions,
};
use std::time::Instant;

fn timed<T>(f: impl FnOnce() -> T) -> (T, u128) {
    let start = Instant::now();
    let result = f();
    (result, start.elapsed().as_micros())
}

fn main() {
    let target = BinTarget::Classical128;
    let c27 = BinPcsParams::for_target(27, target).unwrap();
    println!(
        "c27 word_vars={} input_table_bytes={}",
        c27.word_vars,
        8usize << c27.word_vars
    );
    let program = SemVmProgram::embedded_oblivious_branch_and_loop().unwrap();
    let exec = program
        .execute(0, 101, 6, 50, [1, 2, 3, 4], vec![])
        .unwrap();
    let stmt = &exec.statement;
    assert_eq!(stmt.outcome, SemOutcome::Ok);
    assert_eq!(exec.activation_counts, [1, 0, 1, 7]);
    let fuel = stmt.fuel_limit.checked_sub(stmt.fuel_out).unwrap();
    let envelope = CondSClkEnvelope::new(vec![0, 0, 0, 3], None, None);
    envelope
        .clone()
        .with_fuel_envelope(fuel)
        .check_execution_fits(&exec)
        .unwrap();
    println!(
        "fuel_spent={fuel} below_spent_refused={}",
        envelope
            .with_fuel_envelope(fuel - 1)
            .check_execution_fits(&exec)
            .is_err()
    );

    for encoding in [OpeningEncoding::Merged, OpeningEncoding::CanopyPaths] {
        let (proof, prove_us) = timed(|| {
            program
                .prove(&exec, &SemProveOptions::new(SemBinPcsPolicy::new(target, dsig_binfield::Destination::Offchain).with_encoding(encoding), [29; 32]))
                .unwrap()
        });
        let bytes = proof.to_bytes();
        let proof = SemVmBinPcsProof::from_bytes(&bytes).unwrap();
        assert_eq!(proof.to_bytes(), bytes);
        program
            .verify(stmt, &proof, &SemBinPcsPolicy::new(target, dsig_binfield::Destination::Offchain).with_encoding(encoding))
            .unwrap();
        let (params, claims, state) = program
            .binpcs_opening_input(stmt, &SemBinPcsPolicy::new(target, dsig_binfield::Destination::Offchain).with_encoding(encoding), &proof)
            .unwrap();
        let expected =
            binpcs_opening_stmt_digest(&params, &state, &proof.opening.commitment.root, &claims);
        println!(
            "{encoding:?} proof_bytes={} prove_us={prove_us}",
            bytes.len()
        );
        let (advice, _) = program
            .collect_binpcs_deferred_advice(stmt, &SemBinPcsPolicy::new(target, dsig_binfield::Destination::Offchain).with_encoding(encoding), &proof)
            .unwrap();
        // The first sample initializes any lazy caches. Report all subsequent
        // samples, with no pass/fail threshold on wall clock.
        for sample in 0..=5 {
            let ((collected, collector_oracles), collect_us) = timed(|| {
                program
                    .collect_binpcs_deferred_advice(stmt, &SemBinPcsPolicy::new(target, dsig_binfield::Destination::Offchain).with_encoding(encoding), &proof)
                    .unwrap()
            });
            assert_eq!(advice, collected);
            for opening_now in [false, true] {
                let mut acc = CarriedMatrixAccumulator::new();
                let (result, verify_us) = timed(|| {
                    program.verify_binpcs_deferred(stmt, &SemBinPcsPolicy::new(target, dsig_binfield::Destination::Offchain).with_encoding(encoding), &proof, &collected, opening_now, &mut acc)
                });
                let (digest, oracles) = result.unwrap();
                assert_eq!(digest, expected);
                assert_eq!(collector_oracles.len(), oracles.len());
                let count = acc.len();
                assert!(count > 0);
                let mut pending = acc.into_grouped_by_matrix();
                let ((), decide_us) = timed(|| {
                    for oracle in oracles {
                        if !pending.claims_for(&oracle.matrix_id()).is_empty() {
                            pending.decide(&*oracle).unwrap();
                        }
                    }
                });
                assert!(pending.is_empty());
                if sample > 0 {
                    println!(
                        "sample={sample} opening_now={opening_now} collect_us={collect_us} verify_us={verify_us} decide_us={decide_us} claims={count}"
                    );
                }
            }
        }
    }
    let proof = program
        .prove(&exec, &SemProveOptions::new(SemHidingPolicy::new(BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain), [42; 32]))
        .unwrap();
    let (wire, encode_us) = timed(|| proof.to_bytes());
    let decoded = SemVmZkProof::from_bytes(&wire).unwrap();
    assert_eq!(decoded.to_bytes(), wire);
    program
        .verify(stmt, &decoded, &SemHidingPolicy::new(BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain))
        .unwrap();
    assert_eq!(proof.byte_len(), wire.len());
    let payload = proof.payload_len();
    let framing = wire.len().checked_sub(payload).expect("payload fits wire");
    println!(
        "zk_payload_bytes={payload} zk_framing_bytes={framing} zk_wire_bytes={} encode_us={encode_us}",
        wire.len()
    );
}
