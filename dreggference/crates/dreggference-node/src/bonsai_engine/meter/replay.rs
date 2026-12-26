//! Reconstruct the forward state from a previously authenticated token
//! prefix. This is local computation only. It neither samples nor pays.

use super::super::{
    engine_err, forward_trunk, pack_stapled_weight, precommit_stapled_model_weights,
    require_stapled_ptq1, stapled_projection, stapled_prompt_digest_for_tokens, BonsaiGgufModel,
    BonsaiMixerWeights, BonsaiModelState, BonsaiProjStats, BonsaiProjectionBackend,
    BonsaiPtq1Weight, BonsaiRunConfig, InferenceError, ScaleQuantMode, SharedStapledWeightCache,
    StapledReplayModel, StapledStepChain, TokenMathMode, VerifiableTokenMode,
};
use super::handoff::MAX_GENERATION_STEPS;
use bonsai_model::four_russians_sumcheck::{fp_from_i128, fp_to_centered_i64};

pub(super) fn fingerprint(
    model: &BonsaiGgufModel,
    config: &BonsaiRunConfig,
    commitment: &[u8; 32],
) -> [u8; 32] {
    let plan = model.verifiable_model_plan_digest(
        VerifiableTokenMode::ChunkBuf,
        config.chunk_buf_config(),
        config.act_bits,
        (ScaleQuantMode::ColMaxNorm7, config.act_bits),
    );
    // The portable plan covers tensor bytes and execution regimes. A fused
    // matrix also needs the precise split into separately consumed outputs.
    let mut h = blake3::Hasher::new_derive_key("dreggference/inference/model-plan/v1");
    h.update(commitment).update(&plan);
    for layer in &model.layers {
        let mixer = match &layer.mixer {
            BonsaiMixerWeights::Gdn(g) => &g.in_proj,
            BonsaiMixerWeights::FullAttn(a) => &a.in_proj,
        };
        for fused in [mixer, &layer.ffn_gate_up] {
            h.update(&(fused.widths.len() as u64).to_le_bytes());
            for width in &fused.widths {
                h.update(&(*width as u64).to_le_bytes());
            }
        }
    }
    h.finalize().into()
}

pub fn model_plan(model: &StapledReplayModel<'_>, config: &BonsaiRunConfig) -> [u8; 32] {
    match model.registered {
        Some(owner) => owner.plan_for(config),
        None => fingerprint(model.model, config, &model.model_commitment()),
    }
}

/// Pack the trunk and LM head once for both restoration and future proofs.
pub(super) fn prepare_worker(
    model: &BonsaiGgufModel,
    config: &BonsaiRunConfig,
) -> Result<([u8; 32], SharedStapledWeightCache, [u8; 32]), InferenceError> {
    config.validate()?;
    let (cache, commitment, count) =
        precommit_stapled_model_weights(&model.worker_weights(false, true))?;
    if cache.len() != count {
        return Err(engine_err("ambiguous projection name in worker model"));
    }
    Ok((fingerprint(model, config, &commitment), cache, commitment))
}

// Count actual replay pack calls on the invoking test thread. Parallel
// tests and one-time model registration do not contribute to this cost.
#[cfg(test)]
thread_local! {
    pub(super) static LOCAL_PACKS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

pub(super) struct LocalProjections<'a> {
    projections: usize,
    vrf_head: bool,
    act_bits: u8,
    cache: Option<&'a SharedStapledWeightCache>,
}

impl<'a> LocalProjections<'a> {
    pub(super) fn new(config: &BonsaiRunConfig, cache: Option<&'a SharedStapledWeightCache>) -> Self {
        Self {
            projections: 0,
            vrf_head: false,
            act_bits: config.act_bits,
            cache,
        }
    }
}

impl BonsaiProjectionBackend for LocalProjections<'_> {
    fn prepare_weight(&mut self, weight: &BonsaiPtq1Weight) -> Result<(), InferenceError> {
        require_stapled_ptq1(weight)
    }

    fn project_rotated(
        &mut self,
        weight: &BonsaiPtq1Weight,
        x_rot: &[f32],
        rows: usize,
    ) -> Result<Vec<f32>, InferenceError> {
        require_stapled_ptq1(weight)?;
        // Deliberately repack on later windows for verifier-only clients.
        // The small disk checkpoint contains OuterLab71 rows, not packed trits.
        // Keeping the whole trunk here would impose worker memory on buyers.
        // Only one locally packed matrix is live at a time.
        let local;
        let packed = if let Some(cache) = self.cache {
            cache
                .get(&weight.name)
                .ok_or_else(|| engine_err("missing precommitted worker weight"))?
                .0
                .as_ref()
        } else {
            local = pack_stapled_weight(weight)?;
            #[cfg(test)]
            LOCAL_PACKS.set(LOCAL_PACKS.get() + 1);
            &local
        };
        let mut projection = stapled_projection(packed, weight, x_rot, rows, self.act_bits)?;
        // Prover forwards i128. Replay reads centered Fp61. Refuse to
        // reconstruct if either side would see a different integer.
        if projection
            .y_i128
            .iter()
            .any(|&v| i128::from(fp_to_centered_i64(fp_from_i128(v))) != v)
        {
            return Err(engine_err("projection exceeds centered field range"));
        }
        if self.vrf_head {
            // The paid sampler uses the f32 scale committed in the bundle,
            // including its positive floor. Trunk rows keep their original
            // scales. Each integer passed the centered Fp61 check above.
            let scale = f32::from_bits(projection.last_row_scale_bits);
            if rows != 1 || !scale.is_finite() || scale <= 0.0 {
                return Err(engine_err("invalid receipt head scale or shape"));
            }
            for (out, y) in projection.proved_out.iter_mut().zip(&projection.y_i128) {
                *out = ((*y as f64) * f64::from(scale)) as f32;
            }
        }
        self.projections += 1;
        Ok(projection.proved_out)
    }

    fn stats(&self) -> BonsaiProjStats {
        BonsaiProjStats {
            projections: self.projections,
            ..Default::default()
        }
    }
}

type Restored = (BonsaiModelState, Vec<u32>, StapledStepChain);

pub(super) fn rebuild(
    model: &StapledReplayModel<'_>,
    config: &BonsaiRunConfig,
    prompt: &[u32],
    accepted: &[u32],
) -> Result<Restored, InferenceError> {
    // Only an immutable local registration can supply this map. A
    // matching name or a caller-provided commitment alone is insufficient.
    let cache = model.registered.and_then(|owner| owner.ready_weights());
    restore(
        model.model,
        config,
        prompt,
        accepted,
        &mut LocalProjections::new(config, cache.as_ref()),
    )
}

pub(super) fn rebuild_cached(
    model: &BonsaiGgufModel,
    config: &BonsaiRunConfig,
    prompt: &[u32],
    accepted: &[u32],
    cache: &SharedStapledWeightCache,
) -> Result<Restored, InferenceError> {
    restore(
        model,
        config,
        prompt,
        accepted,
        &mut LocalProjections::new(config, Some(cache)),
    )
}

// Bound decode scratch independently of history length. A long prompt
// already fits the original prefill. Keep it intact to avoid repacking
// the entire model repeatedly on short continuations.
// A window can span a ChunkBuf flush. All inputs here already belong to
// an authenticated causal prefix, so no draw depends on an unverified row.
const RESTORE_ROWS: usize = 8;

fn restore_windows(
    prompt: &[u32],
    consumed: &[u32],
    mut visit: impl FnMut(&[u32]) -> Result<(), InferenceError>,
) -> Result<(), InferenceError> {
    let mut rest = consumed;
    if prompt.len() >= RESTORE_ROWS || rest.is_empty() {
        visit(prompt)?;
    } else {
        let mut rows = [0; RESTORE_ROWS];
        let take = rest.len().min(RESTORE_ROWS - prompt.len());
        let count = prompt.len() + take;
        rows[..prompt.len()].copy_from_slice(prompt);
        rows[prompt.len()..count].copy_from_slice(&rest[..take]);
        visit(&rows[..count])?;
        rest = &rest[take..];
    }
    for rows in rest.chunks(RESTORE_ROWS) {
        visit(rows)?;
    }
    Ok(())
}

fn restore(
    model: &BonsaiGgufModel,
    config: &BonsaiRunConfig,
    prompt: &[u32],
    accepted: &[u32],
    backend: &mut LocalProjections<'_>,
) -> Result<Restored, InferenceError> {
    if prompt.is_empty()
        || accepted.len() > MAX_GENERATION_STEPS
        || prompt
            .iter()
            .chain(accepted)
            .any(|&t| t as usize >= model.config.vocab_size)
    {
        return Err(engine_err("invalid prompt or accepted token history"));
    }
    let mut state = BonsaiModelState::new_for_model(model, config.try_chunk_buf_config()?);
    let mut chain = StapledStepChain::new(stapled_prompt_digest_for_tokens(prompt));
    let Some((&pending, consumed)) = accepted.split_last() else {
        return Ok((state, prompt.to_vec(), chain));
    };
    // Run only the trunk. The latest draw remains the input to the next
    // live step. Advance the chain for every accepted draw, including it.
    restore_windows(prompt, consumed, |rows| {
        forward_trunk(
            model,
            backend,
            &mut state,
            rows,
            TokenMathMode::Portable,
            None,
            |_, _| {},
        )?;
        Ok(())
    })?;
    for (step, &token) in accepted.iter().enumerate() {
        chain.advance(step as u64, token);
    }
    Ok((state, vec![pending], chain))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bonsai_engine::{fixtures::synth_bonsai_model, forward_tokens_verifiable};

    // Independent per-payment reference. Preserve the original prompt
    // boundary, then consume one previous token for each subsequent step.
    fn sequential(
        model: &BonsaiGgufModel,
        config: &BonsaiRunConfig,
        prompt: &[u32],
        accepted: &[u32],
        backend: &mut LocalProjections<'_>,
    ) -> Restored {
        let mut state = BonsaiModelState::new_for_model(model, config.chunk_buf_config());
        let mut chain = StapledStepChain::new(stapled_prompt_digest_for_tokens(prompt));
        let mut pending = prompt;
        for (i, token) in accepted.iter().enumerate() {
            forward_trunk(
                model,
                backend,
                &mut state,
                pending,
                TokenMathMode::Portable,
                None,
                |_, _| {},
            )
            .unwrap();
            chain.advance(i as u64, *token);
            pending = std::slice::from_ref(token);
        }
        (state, pending.to_vec(), chain)
    }

    #[test]
    fn prefix_windows_preserve_order_and_bound_scratch() {
        let prompt: Vec<_> = (0..35).collect();
        let tokens: Vec<_> = (100..100 + MAX_GENERATION_STEPS as u32).collect();
        for p in 1..=prompt.len() {
            for k in [0, 1, 2, 7, 8, 9, 15, 16, 17, MAX_GENERATION_STEPS - 1] {
                let mut seen = Vec::new();
                let mut calls = 0;
                restore_windows(&prompt[..p], &tokens[..k], |rows| {
                    if rows.len() > RESTORE_ROWS {
                        assert_eq!(rows, &prompt[..p]);
                        assert_eq!(calls, 0);
                    }
                    assert!(!rows.is_empty());
                    seen.extend_from_slice(rows);
                    calls += 1;
                    Ok(())
                })
                .unwrap();
                assert_eq!(calls, (p.min(RESTORE_ROWS) + k).div_ceil(RESTORE_ROWS));
                assert_eq!(seen, [&prompt[..p], &tokens[..k]].concat());
            }
        }
    }

    #[test]
    fn authenticated_prefix_rebuild_cost_and_parity() {
        use std::time::Instant;
        let model = synth_bonsai_model(false, &mut 0x57A9_1ED1);
        let config = BonsaiRunConfig {
            chunk_w: 8,
            ..Default::default()
        };
        let (_, cache, _) = prepare_worker(&model, &config).unwrap();
        let prompt: Vec<_> = (1..=17).collect();
        let tokens: Vec<_> = (20..=35).collect();
        for (p, k) in [(7, 0), (7, 2), (7, 3), (1, 16), (17, 1), (17, 16)] {
            for shared in [None, Some(&cache)] {
                let mut reference = LocalProjections::new(&config, shared);
                let mut batched = LocalProjections::new(&config, shared);
                let start = Instant::now();
                let (a, x, c) =
                    sequential(&model, &config, &prompt[..p], &tokens[..k], &mut reference);
                let serial = start.elapsed();
                let start = Instant::now();
                let (b, y, d) =
                    restore(&model, &config, &prompt[..p], &tokens[..k], &mut batched).unwrap();
                let windowed = start.elapsed();
                assert!(a.state_bit_eq(&b, false), "prompt={p} accepted={k}");
                assert_eq!((x, c), (y, d));
                let matrices = model.worker_weights(false, true).len() - 1;
                let windows = if k == 0 {
                    0
                } else {
                    (p.min(RESTORE_ROWS) + k - 1).div_ceil(RESTORE_ROWS)
                };
                assert_eq!(reference.projections, matrices * k);
                assert_eq!(batched.projections, matrices * windows);
                eprintln!("prefix prompt={p} accepted={k} cached={} projections={}→{} sequential={serial:?} windowed={windowed:?}",shared.is_some(),reference.projections,batched.projections);
            }
        }
    }

    #[test]
    fn state_only_restores_paid_prefix() {
        let model = synth_bonsai_model(false, &mut 0x57A9_1ED1);
        let config = BonsaiRunConfig {
            chunk_w: 8,
            ..Default::default()
        };
        // Prefill seven rows, cross a ChunkBuf boundary on decode, then
        // continue past it. The last draw must still be pending.
        let prompt = [1, 2, 3, 4, 5, 6, 7];
        let accepted = [8, 9, 10];
        let mut live = BonsaiModelState::new_for_model(&model, config.chunk_buf_config());
        let mut full = LocalProjections::new(&config, None);
        let mut chain = StapledStepChain::new(stapled_prompt_digest_for_tokens(&prompt));
        let mut input = &prompt[..];
        let step =
            |backend: &mut LocalProjections<'_>, state: &mut BonsaiModelState, tokens: &[u32]| {
                forward_tokens_verifiable(
                    &model,
                    backend,
                    state,
                    tokens,
                    VerifiableTokenMode::ChunkBuf,
                    true,
                    None,
                )
                .unwrap()
            };
        for (i, token) in accepted.iter().enumerate() {
            step(&mut full, &mut live, input);
            chain.advance(i as u64, *token);
            input = std::slice::from_ref(token);
        }
        let mut replay = LocalProjections::new(&config, None);
        let (mut restored, pending, restored_chain) =
            restore(&model, &config, &prompt, &accepted, &mut replay).unwrap();
        assert!(live.state_bit_eq(&restored, false));
        assert_eq!(pending.as_slice(), input);
        assert_eq!(restored_chain, chain);
        assert_eq!(
            full.projections,
            model.worker_weights(false, true).len() * accepted.len()
        );
        assert_eq!(
            replay.projections,
            (model.worker_weights(false, true).len() - 1)
                * (prompt.len() + accepted.len() - 1).div_ceil(RESTORE_ROWS)
        );
        eprintln!(
            "paid prefix projections: full={} state-only={}",
            full.projections, replay.projections
        );

        // Both continuations still compute and commit every live projection.
        let (_, _, acts, logits) = step(&mut full, &mut live, input);
        let (_, _, acts2, logits2) = step(&mut replay, &mut restored, &pending);
        assert_eq!((acts, logits), (acts2, logits2));
        assert!(live.state_bit_eq(&restored, false));
    }
}

#[cfg(test)]
mod window;

/// A ragged cohort must agree with independent executions of the existing
/// local replay path. No OpenWeight response supplies the reference values.
#[test]
#[ignore = "requires pinned DREGG_BONSAI_2B_GGUF"]
fn open_weight_matches_local_paid_prefill() {
    use super::super::{
        argmax_f32, forward_tokens_verifiable, BonsaiModelState, VerifiableTokenMode,
    };
    use crate::paid_service::{config, PaidModel};
    dark_3pc_core::par::set_num_threads(2);
    let path = std::path::PathBuf::from(std::env::var_os("DREGG_BONSAI_2B_GGUF").unwrap());
    let paid = PaidModel::load(&path).unwrap();
    let prompts = vec![vec![760], vec![314, 760], vec![760, 279, 314, 279]];
    let mut trace = tempfile::tempfile().unwrap();
    let made = super::open_weight::prove(&paid, &prompts, &mut trace).unwrap();
    std::io::Seek::rewind(&mut trace).unwrap();
    let checked = super::open_weight::verify(&paid, &prompts, trace).unwrap();
    assert_eq!(made, checked);
    let model = paid.model();
    let cfg = config();
    for (i, prompt) in prompts.iter().enumerate() {
        let mut state = BonsaiModelState::new_for_model(model, cfg.chunk_buf_config());
        let mut local = LocalProjections::new(&cfg, None);
        let (_, logits, acts, digest) = forward_tokens_verifiable(
            model,
            &mut local,
            &mut state,
            prompt,
            VerifiableTokenMode::ChunkBuf,
            true,
            None,
        )
        .unwrap();
        assert_eq!(local.projections, 97);
        assert_eq!(checked[i].activation_digest, acts);
        assert_eq!(checked[i].logit_digest, digest);
        assert_eq!(checked[i].argmax, argmax_f32(&logits));
    }
}

/// One portable paid-model step, without proving or sampling. The caller
/// supplies the authenticated prefix state and must discard it on error.
/// This root covers the current step. Bind it to the plan and previous
/// step in the receipt, independently of the registered VRF chain.
pub(super) fn receipt_forward(
    model: &BonsaiGgufModel,
    state: &mut BonsaiModelState,
    input: &[u32],
) -> Result<(Vec<f32>, [u8; 32], [u8; 32]), InferenceError> {
    observed_forward(model, state, input, |_, _| {})
}

pub(super) fn leaf(index: usize, values: &[f32]) -> [u8; 32] {
    let mut leaf = blake3::Hasher::new_derive_key("epoch27/whole-prefix-boundary/v1");
    leaf.update(&(index as u64).to_le_bytes());
    super::super::hash_f32_row(&mut leaf, values);
    leaf.finalize().into()
}

pub(super) fn step_hasher(layers: usize) -> blake3::Hasher {
    let mut root = blake3::Hasher::new_derive_key("dreggference/bonsai-2b/step-boundaries/v1");
    root.update(&((layers + 1) as u64).to_le_bytes());
    root
}

pub(super) fn observed_forward(
    model: &BonsaiGgufModel,
    state: &mut BonsaiModelState,
    input: &[u32],
    mut observe: impl FnMut([u8; 32], &[f32]),
) -> Result<(Vec<f32>, [u8; 32], [u8; 32]), InferenceError> {
    VerifiableTokenMode::ChunkBuf.validate_lm_head(true, None, state.uses_exact_fp32_gdn())?;
    let config = crate::paid_service::config();
    let mut backend = LocalProjections::new(&config, None);
    let mut root = step_hasher(model.layers.len());
    let (hidden, _) = forward_trunk(
        model,
        &mut backend,
        state,
        input,
        TokenMathMode::Portable,
        None,
        |index, x| {
            let digest = leaf(index, x);
            root.update(&digest);
            observe(digest, x);
        },
    )?;
    if state.total_gdn_wraps() != 0 {
        return Err(engine_err("ChunkBuf wrap during receipt forward"));
    }
    let (logits, digest) = readout(model, &mut backend, &hidden)?;
    Ok((logits, digest, root.finalize().into()))
}

pub(super) fn readout(
    model: &BonsaiGgufModel,
    backend: &mut LocalProjections<'_>,
    hidden: &[f32],
) -> Result<(Vec<f32>, [u8; 32]), InferenceError> {
    use super::super::verifiable_logit_digest;
    let last = &hidden[hidden.len() - model.config.hidden_size..];
    backend.vrf_head = true;
    let logits = model.lm_head_rows(backend, last, 1, &model.output_norm, true, None)?;
    if logits.len() != model.config.vocab_size || logits.iter().any(|v| !v.is_finite()) {
        return Err(engine_err("invalid receipt logits"));
    }
    let digest = verifiable_logit_digest(&logits);
    Ok((logits, digest))
}

#[test]
fn receipt_forward_matches_paid_draw_and_ordered_boundaries() {
    use super::super::{
        fixtures::synth_bonsai_model, run_stapled_bonsai_pass, verifiable_logit_digest,
        BonsaiLayerReplay, ClearFp32Backend, StapledBonsaiBackend,
    };
    use bonsai_model::four_russians_sumcheck::VrfServerCommitment;

    let model = synth_bonsai_model(false, &mut 0x57A9_1ED1);
    let cfg = crate::paid_service::config();
    let mut paid = StapledBonsaiBackend::new(
        ClearFp32Backend::default(),
        "Ternary-Bonsai-2-2B",
        cfg.act_bits,
        None,
    )
    .for_meter();
    let fresh = || BonsaiModelState::new_for_model(&model, cfg.chunk_buf_config());
    let (mut worker, mut reader) = (fresh(), fresh());
    let mut layers: Vec<_> = (0..model.layers.len())
        .map(|i| BonsaiLayerReplay::new(&model, i, cfg.chunk_buf_config()).unwrap())
        .collect();
    let mut input = vec![1, 2];
    let mut chain = StapledStepChain::new(stapled_prompt_digest_for_tokens(&input));
    for step in 0..2 {
        let server = [10 + step as u8; 32];
        let pass = run_stapled_bonsai_pass(
            &model,
            &mut paid,
            &mut worker,
            &input,
            &chain,
            65_536,
            [3; 32],
            VrfServerCommitment::commit(&server),
            server,
            step,
            None,
        )
        .unwrap();
        let (logits, digest, root) = receipt_forward(&model, &mut reader, &input).unwrap();
        assert_eq!(digest, verifiable_logit_digest(&pass.logits));
        assert!(logits
            .iter()
            .map(|x| x.to_bits())
            .eq(pass.logits.iter().map(|x| x.to_bits())));
        assert_eq!(worker.pos, reader.pos);

        // Rebuild the leaves from independent single-layer execution. This
        // checks embedding inclusion, order, row counts and the exact bits.
        let mut expected =
            blake3::Hasher::new_derive_key("dreggference/bonsai-2b/step-boundaries/v1");
        expected.update(&((layers.len() + 1) as u64).to_le_bytes());
        let mut x = model.embed(&input).unwrap();
        let mut local = LocalProjections::new(&cfg, None);
        for index in 0..=layers.len() {
            if index != 0 {
                x = layers[index - 1].advance(&mut local, &x).unwrap();
            }
            let mut h = blake3::Hasher::new_derive_key("epoch27/whole-prefix-boundary/v1");
            h.update(&(index as u64).to_le_bytes());
            h.update(&(x.len() as u64).to_le_bytes());
            for v in &x {
                h.update(&v.to_le_bytes());
            }
            expected.update(h.finalize().as_bytes());
        }
        assert_eq!(&root, expected.finalize().as_bytes());
        chain.advance(step, pass.bundle.selected_token);
        input = vec![pass.bundle.selected_token];
    }
}
