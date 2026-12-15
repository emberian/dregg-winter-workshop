//! Regression checks for the independently supplied counter statement and wire.
use dsig_sheetpan::{SheetpanStepProof, counter::Counter};
use std::{env, fs};

#[test]
#[ignore = "set DWW_COUNTER_RECEIPT to a five-step SCTR0001 receipt"]
fn independent_counter_statement_and_wire() {
    let path = env::var_os("DWW_COUNTER_RECEIPT").expect("DWW_COUNTER_RECEIPT");
    let bytes = fs::read(path).unwrap();
    let counter = Counter::new().unwrap();
    let initial = [0, 17, 23, 41];
    let last = [5, 17, 23, 41];
    let accepted = counter.verify(&bytes, initial, 5, last).unwrap();
    assert_eq!(accepted.state(), last);
    assert_eq!(accepted.steps(), 5);
    assert_eq!(bytes.len(), 328 + accepted.proof_bytes());
    assert_eq!(bytes.len(), 24920 + accepted.verifier_proof_bytes());
    for index in 0..4 {
        let mut wrong_initial = initial;
        wrong_initial[index] += 1;
        let mut wrong_last = last;
        wrong_last[index] += 1;
        assert!(counter.verify(&bytes, wrong_initial, 5, last).is_err());
        assert!(counter.verify(&bytes, initial, 5, wrong_last).is_err());
        assert!(
            counter
                .verify(&bytes, wrong_initial, 5, wrong_last)
                .is_err()
        );
    }
    for count in [0, 4, 6, Counter::MAX_STEPS + 1] {
        assert!(counter.verify(&bytes, initial, count, last).is_err());
    }
    for index in [0, 7, 8, 40, 96, 128, 327, 328, 340, bytes.len() - 1] {
        let mut changed = bytes.clone();
        changed[index] ^= 1;
        assert!(
            counter.verify(&changed, initial, 5, last).is_err(),
            "word at byte {index}"
        );
    }
    let mut extended = bytes.clone();
    extended.push(0);
    assert!(counter.verify(&extended, initial, 5, last).is_err());
    assert!(
        counter
            .verify(&bytes[..bytes.len() - 1], initial, 5, last)
            .is_err()
    );
    let proof = SheetpanStepProof::from_bytes(&bytes[328..]).unwrap();
    for field in 0..5 {
        let mut changed = proof.clone();
        match field {
            0 => changed.stmt.height += 1,
            1 => changed.stmt.total_txs += 64,
            2 => changed.stmt.step_vk_digest[49] ^= 1,
            3 => changed.stmt.genesis_state[31] ^= 1,
            _ => changed.stmt.current_state[31] ^= 1,
        }
        let wire = [bytes[..328].to_vec(), changed.to_bytes()].concat();
        assert!(counter.verify(&wire, initial, 5, last).is_err());
    }
    println!(
        "accepted full receipt {} bytes and rejected 34 changed public inputs or encodings",
        bytes.len()
    );
}
