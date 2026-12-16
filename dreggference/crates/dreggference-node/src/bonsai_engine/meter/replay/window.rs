//! Replay a known prefix in one causal pass. This checks numerical parity
//! only. A paid window must additionally verify each draw and its predecessor.
use super::{BonsaiGgufModel, BonsaiModelState, BonsaiRunConfig, LocalProjections};
use crate::bonsai_engine::{
    forward_tokens_impl, forward_tokens_verifiable, SpeculativeFlush, TokenMathMode, VerifiableTokenMode,
};

#[test]
#[ignore = "requires DREGG_BONSAI_2B_GGUF"]
fn portable_window_matches_paid_replay() {
    let path = std::path::PathBuf::from(std::env::var_os("DREGG_BONSAI_2B_GGUF").unwrap());
    let bytes = std::fs::read(path).unwrap();
    let digest = dreggference_wire::receipt::sha256(&[&bytes]);
    assert_eq!(
        digest.map(|b| format!("{b:02x}")).concat(),
        "36061ad406df8a4903a6db005be350c50fabfaf717f9ef0acf4b76adcd9929fa"
    );
    let model = BonsaiGgufModel::load_reader(std::io::Cursor::new(bytes), false).unwrap();
    check_window(&model, [760, 6511, 314, 9338, 369], [11751, 13, 198, 760]);
}

#[test]
fn synthetic_portable_window_matches_paid_replay() {
    let model = crate::bonsai_engine::fixtures::synth_bonsai_model(false, &mut 0x57A9_1ED1);
    check_window(&model, [1, 5, 11, 23, 7], [3, 9, 16, 17]);
}

fn check_window(model: &BonsaiGgufModel, prompt: [u32; 5], draws: [u32; 4]) {
    let config = BonsaiRunConfig {
        chunk_w: 8,
        ..Default::default()
    };
    let mut backend = LocalProjections::new(&config, None);
    let state = || BonsaiModelState::new_for_model(model, config.try_chunk_buf_config().unwrap());
    let (mut sequential, mut batch) = (state(), state());
    // The final draw is the first input after the ChunkBuf rollover.
    assert!(prompt
        .iter()
        .chain(&draws)
        .all(|&t| (t as usize) < model.config.vocab_size));
    let rows = [&prompt[..], &draws[..3]].concat();
    let outputs = forward_tokens_impl(
        model,
        &mut backend,
        &mut batch,
        &rows,
        true,
        None,
        TokenMathMode::Portable,
        Some(SpeculativeFlush::Eager),
    )
    .unwrap();
    let width = model.config.vocab_size;
    assert_eq!(outputs.logits.len(), rows.len() * width);
    let mut step = |s: &mut BonsaiModelState, input: &[u32]| {
        forward_tokens_verifiable(
            model,
            &mut backend,
            s,
            input,
            VerifiableTokenMode::ChunkBuf,
            true,
            None,
        )
        .unwrap()
    };
    for i in 0..draws.len() {
        let input = if i == 0 {
            &prompt[..]
        } else {
            &draws[i - 1..i]
        };
        let (_, logits, _, _) = step(&mut sequential, input);
        let start = (prompt.len() - 1 + i) * width;
        let row = &outputs.logits[start..start + width];
        assert!(
            row.iter()
                .map(|x| x.to_bits())
                .eq(logits.iter().map(|x| x.to_bits())),
            "window row {i}"
        );
    }
    assert!(sequential.state_bit_eq(&batch, false));
    assert_eq!(batch.pos, config.chunk_w);
    let pending = &draws[3..];
    let (_, a, acts_a, hash_a) = step(&mut sequential, pending);
    let (_, b, acts_b, hash_b) = step(&mut batch, pending);
    assert_eq!((acts_a, hash_a), (acts_b, hash_b));
    assert!(a
        .iter()
        .map(|x| x.to_bits())
        .eq(b.iter().map(|x| x.to_bits())));
    assert!(sequential.state_bit_eq(&batch, false));
}
