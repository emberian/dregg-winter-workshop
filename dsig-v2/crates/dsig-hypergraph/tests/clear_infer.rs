//! One token and a block of tokens of the Lean-emitted nano model, recomputed, proved in the
//! clear and checked (`dsig_hypergraph::clear_infer`).

use std::time::Instant;

use dsig_hypergraph::clear_infer::{CLEAR_INFER_NANO_PIN, ClearError, Model, State, StepInput, StepReceipt};

fn nano() -> Model {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/descriptors/clear_infer_nano.dsig.cbor");
    Model::load_pinned(&std::fs::read(path).unwrap(), CLEAR_INFER_NANO_PIN).unwrap()
}

/// The steps of a session: `(input, state before, state after, sampled token)`.
type Steps = Vec<(StepInput, State, State, u32)>;

/// Feed the prompt, then feed each sampled token back. Returns every step and the sampled tokens.
fn session(model: &Model, inv_t: u32, prompt: &[u32], draws: &[u32]) -> (Steps, Vec<u32>) {
    let k = prompt.len();
    let (mut state, mut last, mut steps, mut tokens) = (State::default(), 0, Vec::new(), Vec::new());
    for t in 0..k + draws.len() - 1 {
        let sampling = t + 1 >= k;
        let input = StepInput {
            tok: if t < k { prompt[t] } else { last },
            pos: t as u32,
            draw: if sampling { draws[t + 1 - k] } else { 0 },
            inv_t,
        };
        let (next, token) = model.replay_step(&input, &state).unwrap();
        steps.push((input, state, next.clone(), token));
        state = next;
        last = token;
        if sampling {
            tokens.push(token);
        }
    }
    (steps, tokens)
}

#[test]
fn recomputation_gives_the_tokens_lean_computed() {
    let model = nano();
    let kat = model.kat().clone();
    let (steps, tokens) = session(&model, kat.inv_t, &kat.prompt, &kat.draws);
    assert_eq!(tokens, kat.tokens);
    assert_eq!(model.replay_block(kat.inv_t, &kat.prompt, &kat.draws).unwrap(), kat.tokens);
    // The state is carried: a later step from a fresh state samples from a different context.
    let (input, before, after, _) = &steps[2];
    assert_ne!(before.digest(model.step()), State::default().digest(model.step()));
    assert_ne!(model.replay_step(input, &State::default()).unwrap().0.digest(model.step()), after.digest(model.step()));
    // Another draw or temperature is another computation, and it stays a total one.
    let other: Vec<u32> = kat.draws.iter().map(|d| d ^ 0x5555_5555).collect();
    let t1 = model.replay_block(kat.inv_t, &kat.prompt, &other).unwrap();
    let t2 = model.replay_block(0, &kat.prompt, &kat.draws).unwrap();
    assert!(t1 != kat.tokens || t2 != kat.tokens);
    assert!(t1.iter().chain(&t2).all(|t| (*t as usize) < model.vocab()));
}

#[test]
fn one_whole_token_is_proved_and_checked() {
    let model = nano();
    let kat = model.kat().clone();
    let (steps, _) = session(&model, kat.inv_t, &kat.prompt, &kat.draws);
    // The step that samples the first token, with the state the prompt left.
    let (input, before, after, token) = &steps[kat.prompt.len() - 1];
    let start = Instant::now();
    let (next, sampled, proof) = model.prove_step(input, before).unwrap();
    let proving = start.elapsed();
    assert_eq!((&next, sampled), (after, *token));
    let start = Instant::now();
    model.verify_step(input, before, after, *token, &proof).unwrap();
    eprintln!(
        "clear_infer nano step: advice={} zero_wires={} state_words={} prove={proving:?} verify={:?} proof_bytes={}",
        model.step().advice_len(),
        model.step().zero_wires(),
        after.len(),
        start.elapsed(),
        proof.len()
    );

    // The proof is of this statement only.
    let other_token = (*token + 1) % model.vocab() as u32;
    assert!(matches!(model.verify_step(input, before, after, other_token, &proof), Err(ClearError::Proof(_))));
    let other_input = StepInput { draw: input.draw ^ 1, ..*input };
    assert!(matches!(model.verify_step(&other_input, before, after, *token, &proof), Err(ClearError::Proof(_))));
    let (_, earlier, _, _) = &steps[0];
    assert!(matches!(model.verify_step(input, earlier, after, *token, &proof), Err(ClearError::Proof(_))));
    assert!(matches!(model.verify_step(input, before, before, *token, &proof), Err(ClearError::Proof(_))));
    let mut changed = proof.clone();
    let mid = changed.len() / 2;
    changed[mid] ^= 1;
    assert!(model.verify_step(input, before, after, *token, &changed).is_err());
    assert_eq!(model.verify_step(input, before, after, *token, &proof[..proof.len() - 1]), Err(ClearError::Encoding));
}

#[test]
fn every_step_of_a_session_is_proved_and_the_states_link() {
    let model = nano();
    let kat = model.kat().clone();
    let (steps, tokens) = session(&model, kat.inv_t, &kat.prompt, &kat.draws);
    assert_eq!(tokens, kat.tokens);
    let mut state = State::default();
    for (input, before, after, token) in &steps {
        // A receiver holds only the previous step's state, the proof, and what the step claims.
        assert_eq!(before, &state);
        let (_, _, proof) = model.prove_step(input, before).unwrap();
        model.verify_step(input, &state, after, *token, &proof).unwrap();
        state = after.clone();
    }
}

#[test]
fn a_block_of_tokens_is_one_proof() {
    let model = nano();
    let kat = model.kat().clone();
    let start = Instant::now();
    let (tokens, proof) = model.prove_block(kat.inv_t, &kat.prompt, &kat.draws).unwrap();
    let proving = start.elapsed();
    assert_eq!(tokens, kat.tokens);
    let start = Instant::now();
    model.verify_block(kat.inv_t, &kat.prompt, &kat.draws, &tokens, &proof).unwrap();
    let block = model.block(kat.prompt.len(), kat.draws.len()).unwrap();
    eprintln!(
        "clear_infer nano block ({}, {}): advice={} zero_wires={} prove={proving:?} verify={:?} proof_bytes={}",
        kat.prompt.len(),
        kat.draws.len(),
        block.advice_len(),
        block.zero_wires(),
        start.elapsed(),
        proof.len()
    );

    let mut other = tokens.clone();
    *other.last_mut().unwrap() = (other.last().unwrap() + 1) % model.vocab() as u32;
    assert!(matches!(model.verify_block(kat.inv_t, &kat.prompt, &kat.draws, &other, &proof), Err(ClearError::Proof(_))));
    let mut prompt = kat.prompt.clone();
    prompt[0] = (prompt[0] + 1) % model.vocab() as u32;
    assert!(matches!(model.verify_block(kat.inv_t, &prompt, &kat.draws, &tokens, &proof), Err(ClearError::Proof(_))));
    assert!(matches!(model.verify_block(kat.inv_t + 1, &kat.prompt, &kat.draws, &tokens, &proof), Err(ClearError::Proof(_))));
    // An input outside what the program admits has no proof to check.
    assert_eq!(model.verify_block(1025, &kat.prompt, &kat.draws, &tokens, &proof), Err(ClearError::Admit { index: 0 }));
}

#[test]
fn a_step_proof_is_the_evidence_against_a_wrong_step_receipt() {
    let model = nano();
    let kat = model.kat().clone();
    let (steps, _) = session(&model, kat.inv_t, &kat.prompt, &kat.draws);
    let (input, before, after, token) = &steps[2];
    let honest = model.step_receipt(input, before).unwrap();
    assert_eq!((honest.token, honest.state_out), (*token, after.digest(model.step())));
    let (_, _, proof) = model.prove_step(input, before).unwrap();
    // The proof confirms the honest receipt and contradicts one that names another token or
    // another next state.
    assert_eq!(model.step_contradicts(&honest, before, after, *token, &proof), Ok(false));
    let wrong_token = StepReceipt { token: (*token + 1) % model.vocab() as u32, ..honest };
    assert_eq!(model.step_contradicts(&wrong_token, before, after, *token, &proof), Ok(true));
    let wrong_state = StepReceipt { state_out: before.digest(model.step()), ..honest };
    assert_eq!(model.step_contradicts(&wrong_state, before, after, *token, &proof), Ok(true));
    // Evidence has to be about the receipt's own state and input, and has to check.
    let (_, earlier, _, _) = &steps[1];
    assert_eq!(model.step_contradicts(&wrong_token, earlier, after, *token, &proof), Err(ClearError::Statement));
    let other_draw = StepReceipt { input: StepInput { draw: input.draw ^ 1, ..*input }, ..wrong_token };
    assert!(matches!(model.step_contradicts(&other_draw, before, after, *token, &proof), Err(ClearError::Proof(_))));
    // No proof shows the wrong token: a claimed outcome the step does not have fails to check.
    assert!(model.step_contradicts(&honest, before, after, wrong_token.token, &proof).is_err());
}

#[test]
fn a_block_of_any_shape_within_the_context_is_one_proof_of_the_chained_steps() {
    let model = nano();
    let kat = model.kat().clone();
    // One prompt token and four sampled: every position of the context, and not the shape Lean
    // ran. The block circuit is the step instanced per position, so its tokens are the tokens of
    // the chained steps.
    let (prompt, draws) = (&kat.prompt[..1], [kat.draws[0], kat.draws[1], kat.draws[2], 7]);
    assert_eq!(prompt.len() + draws.len() - 1, model.context());
    let (_, chained) = session(&model, kat.inv_t, prompt, &draws);
    let (tokens, proof) = model.prove_block(kat.inv_t, prompt, &draws).unwrap();
    assert_eq!(tokens, chained);
    model.verify_block(kat.inv_t, prompt, &draws, &tokens, &proof).unwrap();
    // The shape is part of the statement: the same tokens split differently are another claim.
    assert!(model.verify_block(kat.inv_t, &[prompt[0], tokens[0]], &draws[1..], &tokens[1..], &proof).is_err());
    // A session longer than the context has no circuit.
    assert_eq!(model.prove_block(kat.inv_t, &kat.prompt, &draws).err(), Some(ClearError::Statement));
}

/// Costs on a model file under `tests/measure/` (`infer-emit --cfg small OUT K N` writes a stack
/// with a known-answer session of `K` prompt and `N` sampled tokens; the files are not committed).
fn measure(file: &str) {
    let bytes = std::fs::read(format!("{}/tests/measure/{file}", env!("CARGO_MANIFEST_DIR"))).unwrap();
    let start = Instant::now();
    let model = Model::load(&bytes).unwrap();
    eprintln!("clear_infer measure: file_bytes={} load={:?}", bytes.len(), start.elapsed());
    let kat = model.kat().clone();
    let start = Instant::now();
    let (steps, tokens) = session(&model, kat.inv_t, &kat.prompt, &kat.draws);
    eprintln!("clear_infer measure: {} steps recomputed in {:?}", steps.len(), start.elapsed());
    assert_eq!(tokens, kat.tokens);

    let (input, before, after, token) = steps.last().unwrap();
    let start = Instant::now();
    let (_, _, proof) = model.prove_step(input, before).unwrap();
    let proving = start.elapsed();
    let start = Instant::now();
    model.verify_step(input, before, after, *token, &proof).unwrap();
    eprintln!(
        "clear_infer measure step: edges={} advice={} zero_wires={} state_words={} prove={proving:?} verify={:?} proof_bytes={}",
        model.step().hypergraph().num_edges(),
        model.step().advice_len(),
        model.step().zero_wires(),
        after.len(),
        start.elapsed(),
        proof.len()
    );

    let start = Instant::now();
    let block = model.block(kat.prompt.len(), kat.draws.len()).unwrap();
    let building = start.elapsed();
    let start = Instant::now();
    assert_eq!(model.replay_block(kat.inv_t, &kat.prompt, &kat.draws).unwrap(), kat.tokens);
    let replaying = start.elapsed();
    let start = Instant::now();
    let (tokens, proof) = model.prove_block(kat.inv_t, &kat.prompt, &kat.draws).unwrap();
    let proving = start.elapsed();
    assert_eq!(tokens, kat.tokens);
    let start = Instant::now();
    model.verify_block(kat.inv_t, &kat.prompt, &kat.draws, &tokens, &proof).unwrap();
    eprintln!(
        "clear_infer measure block ({}, {}): edges={} advice={} zero_wires={} build={building:?} replay={replaying:?} prove={proving:?} verify={:?} proof_bytes={}",
        kat.prompt.len(),
        kat.draws.len(),
        block.hypergraph().num_edges(),
        block.advice_len(),
        block.zero_wires(),
        start.elapsed(),
        proof.len()
    );
}

/// Half the widths of `BonsaiConfig::tiny_test`: `infer-emit --cfg small tests/measure/small.cbor 2 7`.
#[test]
#[ignore = "needs tests/measure/small.cbor, written by infer-emit"]
fn measure_the_small_stack() {
    measure("small.cbor");
}

/// The widths of `BonsaiConfig::tiny_test`: `infer-emit --cfg tiny tests/measure/tiny.cbor 1 3`.
#[test]
#[ignore = "needs tests/measure/tiny.cbor, written by infer-emit"]
fn measure_the_tiny_stack() {
    measure("tiny.cbor");
}
