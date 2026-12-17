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
    assert_eq!(model.block_shape(), (kat.prompt.len(), kat.draws.len()));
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
    eprintln!(
        "clear_infer nano block {:?}: advice={} zero_wires={} prove={proving:?} verify={:?} proof_bytes={}",
        model.block_shape(),
        model.block().advice_len(),
        model.block().zero_wires(),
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
fn a_session_certificate_is_a_block_proof_or_linked_step_proofs() {
    let model = nano();
    let kat = model.kat().clone();
    // The block circuit's shape: one proof.
    let (tokens, block) = model.prove_session(kat.inv_t, &kat.prompt, &kat.draws).unwrap();
    assert_eq!(tokens, kat.tokens);
    model.verify_session(kat.inv_t, &kat.prompt, &kat.draws, &tokens, &block).unwrap();
    // Another shape: one prompt token and two sampled, as two linked step proofs.
    let (prompt, draws) = (&kat.prompt[..1], &kat.draws[..2]);
    let (tokens, steps) = model.prove_session(kat.inv_t, prompt, draws).unwrap();
    assert_eq!(tokens, session(&model, kat.inv_t, prompt, draws).1);
    model.verify_session(kat.inv_t, prompt, draws, &tokens, &steps).unwrap();
    eprintln!("clear_infer nano session: block certificate {} B, two-step certificate {} B", block.len(), steps.len());
    let mut other = tokens.clone();
    other[1] = (other[1] + 1) % model.vocab() as u32;
    assert!(model.verify_session(kat.inv_t, prompt, draws, &other, &steps).is_err());
    assert!(model.verify_session(kat.inv_t, prompt, &[draws[0], draws[1] ^ 1], &tokens, &steps).is_err());
    assert!(model.verify_session(kat.inv_t, &kat.prompt, &kat.draws, &kat.tokens, &steps).is_err());
}

/// Costs on a model file given by `DSIG_CLEAR_INFER_BUNDLE` (`lake exe infer-emit --tiny OUT K N`
/// writes the widths of `BonsaiConfig::tiny_test`).
#[test]
#[ignore = "needs DSIG_CLEAR_INFER_BUNDLE, a model file written by infer-emit"]
fn measure_a_model_file() {
    let path = std::env::var_os("DSIG_CLEAR_INFER_BUNDLE").unwrap();
    let bytes = std::fs::read(path).unwrap();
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
    let (tokens, proof) = model.prove_block(kat.inv_t, &kat.prompt, &kat.draws).unwrap();
    let proving = start.elapsed();
    assert_eq!(tokens, kat.tokens);
    let start = Instant::now();
    model.verify_block(kat.inv_t, &kat.prompt, &kat.draws, &tokens, &proof).unwrap();
    eprintln!(
        "clear_infer measure block {:?}: edges={} advice={} zero_wires={} prove={proving:?} verify={:?} proof_bytes={}",
        model.block_shape(),
        model.block().hypergraph().num_edges(),
        model.block().advice_len(),
        model.block().zero_wires(),
        start.elapsed(),
        proof.len()
    );
}
