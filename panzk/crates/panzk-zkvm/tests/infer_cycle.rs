//! A block of tokens of the nano model folded into one receipt.
//!
//! The known-answer session of `infer_nano_step.ports` (two prompt tokens, three sampled, four
//! steps) is proved one cycle advance per step from the registered first state. Each step's
//! witness is solved from the Lean circuit's rows alone; the sampled token each step publishes
//! must be the session's (computed by `Prog.run` in Lean when the pair was emitted). A fresh
//! receiver registered from the circuit accepts every receipt and the last one names the
//! session: its state ends in the transcript of the prompt, tokens and draws, and it published
//! the last token. A receipt checked against another token list is refused.
//!
//! ```sh
//! DSIG_THREADS=4 RAYON_NUM_THREADS=4 cargo test --locked -p panzk-zkvm --test infer_cycle -- --nocapture
//! ```
use panzk_zkvm::infer_cycle::{InferCycleError, InferStep, expected_transcript, step_inputs, verify_block};
use std::time::Instant;

#[test]
fn a_block_of_nano_tokens_folds_into_one_receipt() {
    let t = Instant::now();
    let step = InferStep::nano().unwrap();
    let cycle = step.register().unwrap();
    let cap = step.program().capacity();
    eprintln!(
        "infer_cycle: registered in {:?}: words {} rows {} terms {} state {} dimensions {:?}",
        t.elapsed(),
        cap.words,
        cap.rows,
        cap.terms,
        cap.state_words,
        cycle.dimensions()
    );
    let session = step.ports().session.clone();
    let k = session.prompt.len();
    let draws = &session.draws[k - 1..];
    assert_eq!(step_inputs(&session.prompt, draws, session.inv_t).len(), session.draws.len());
    assert_eq!(
        expected_transcript(&session.prompt, &session.tokens, draws, session.inv_t),
        session.transcript
    );

    let t = Instant::now();
    let mut receipt = cycle.leaf([1; 32]).unwrap();
    eprintln!("infer_cycle: leaf in {:?}, {} bytes", t.elapsed(), receipt.len());
    let mut state = step.ports().initial.clone();
    let mut sampled = vec![];
    for (i, inputs) in step_inputs(&session.prompt, draws, session.inv_t).into_iter().enumerate() {
        let w = step.witness(&state, inputs).unwrap();
        let program = step.program();
        let token = *program.public_of(&w).last().unwrap();
        if i + 1 >= k {
            sampled.push(token);
        }
        let t = Instant::now();
        receipt = cycle.advance([i as u64, 0, 0, 0, 0], &receipt, &w, [i as u8 + 2; 32]).unwrap();
        eprintln!("infer_cycle: step {i} token {token} proved in {:?}, {} bytes", t.elapsed(), receipt.len());
        state = program.state_of(&w);
    }
    assert_eq!(sampled, session.tokens);

    let count = [session.draws.len() as u64, 0, 0, 0, 0];
    let receiver = step.register().unwrap();
    assert_eq!(receiver.key_digests(), cycle.key_digests());
    let t = Instant::now();
    let accepted =
        verify_block(&receiver, count, &receipt, &session.prompt, &session.tokens, draws, session.inv_t).unwrap();
    eprintln!("infer_cycle: block of {} steps verified in {:?}", session.draws.len(), t.elapsed());
    assert_eq!(accepted.state[accepted.state.len() - 4..], session.transcript);

    let mut other = session.tokens.clone();
    other[0] ^= 1;
    assert!(matches!(
        verify_block(&receiver, count, &receipt, &session.prompt, &other, draws, session.inv_t),
        Err(InferCycleError::Mismatch("transcript"))
    ));
}
