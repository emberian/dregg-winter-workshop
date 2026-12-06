//! Speculative decoding over the sprayed fleet.
//!
//! One token per sprayed pass wastes the fountain: a `B = 1` query needs `T + 1` droplet rows for `T`
//! mask rows, whereas a batch of `B = K` rows needs only `K + T + 2` droplets for `K` positions. A cheap
//! local drafter (cleartext, at the client) proposes up to `K - 1` continuation tokens; the pending
//! token and the proposals go through the target model as ONE causal batch (every layer's `B = K`
//! activation matrix is sprayed once, not `K` times), and the longest prefix the target agrees with is
//! kept together with the target's own next token. The result is exactly the greedy token sequence of
//! token-by-token decoding, in fewer sprayed rounds.

use crate::tiny_llm::{KvCache, Linear, LlamaCore, LlmError};

/// Proposes continuations from the tokens decided so far.
pub trait Drafter {
    /// Up to `n` guesses for the tokens that follow `context` (prompt plus everything decided).
    fn draft(&mut self, context: &[u32], n: usize) -> Vec<u32>;
}

/// Prompt-lookup drafting: find the most recent earlier occurrence of the longest suffix of the context
/// (up to `max_ngram` tokens) and propose what followed it.
pub struct NgramDrafter {
    pub max_ngram: usize,
}

impl Drafter for NgramDrafter {
    fn draft(&mut self, context: &[u32], n: usize) -> Vec<u32> {
        for len in (1..=self.max_ngram.min(context.len().saturating_sub(1))).rev() {
            let suffix = &context[context.len() - len..];
            // Latest earlier occurrence that still has a continuation.
            if let Some(at) = (0..context.len() - len).rev().find(|&i| &context[i..i + len] == suffix) {
                let follow = &context[at + len..];
                return follow.iter().copied().take(n).collect();
            }
        }
        Vec::new()
    }
}

/// A fixed guess for each output position, for tests: `script[i]` is the proposal for generated token `i`.
pub struct ScriptedDrafter {
    pub prompt_len: usize,
    pub script: Vec<u32>,
}

impl Drafter for ScriptedDrafter {
    fn draft(&mut self, context: &[u32], n: usize) -> Vec<u32> {
        let next = context.len() - self.prompt_len;
        self.script.iter().copied().skip(next).take(n).collect()
    }
}

/// What a speculative run cost.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SpecStats {
    /// Batched target passes (each one sprayed round per projection per layer), the prefill included.
    pub rounds: usize,
    /// Tokens proposed by the drafter and checked.
    pub drafted: usize,
    /// Proposals the target agreed with.
    pub accepted: usize,
    /// Rows of the largest batch.
    pub max_batch: usize,
}

impl SpecStats {
    /// Mean number of draft tokens kept per decoding round.
    pub fn mean_accepted(&self) -> f64 {
        self.accepted as f64 / (self.rounds.saturating_sub(1)).max(1) as f64
    }
}

fn argmax(v: &[f32]) -> u32 {
    let mut best = 0usize;
    for (i, &x) in v.iter().enumerate() {
        if x > v[best] {
            best = i;
        }
    }
    best as u32
}

/// Greedy generation identical to [`LlamaCore::generate`], with at most `k` rows per sprayed pass. The
/// prompt goes through as one batch; each later round feeds the pending token plus up to `k - 1` drafts.
/// `on_token(id)` is called for every token as it is decided.
pub fn speculative_sprayed_generate<L: Linear>(
    core: &LlamaCore,
    lin: &mut L,
    prompt_ids: &[u32],
    max_new: usize,
    stop: &[u32],
    k: usize,
    drafter: &mut dyn Drafter,
    mut on_token: impl FnMut(u32),
) -> Result<(Vec<u32>, SpecStats), LlmError> {
    if prompt_ids.is_empty() {
        return Err(LlmError::Format("empty prompt".into()));
    }
    if k == 0 {
        return Err(LlmError::Format("batch size k must be at least 1".into()));
    }
    let mut stats = SpecStats::default();
    let mut cache = KvCache::new(&core.cfg);
    let mut out: Vec<u32> = Vec::new();
    if max_new == 0 {
        return Ok((out, stats));
    }
    let mut context = prompt_ids.to_vec();
    let rows = core.causal_step_batch(lin, &mut cache, prompt_ids, true, None)?;
    stats.rounds += 1;
    stats.max_batch = prompt_ids.len();
    let mut pending = argmax(rows.last().expect("non-empty prompt"));
    loop {
        on_token(pending);
        if stop.contains(&pending) {
            break;
        }
        out.push(pending);
        context.push(pending);
        if out.len() == max_new {
            break;
        }
        let want = (k - 1).min(max_new - out.len());
        let mut draft = drafter.draft(&context, want);
        draft.truncate(want);
        let mut inputs = vec![pending];
        inputs.extend_from_slice(&draft);
        let base = cache.len;
        let rows = core.causal_step_batch(lin, &mut cache, &inputs, true, None)?;
        stats.rounds += 1;
        stats.drafted += draft.len();
        stats.max_batch = stats.max_batch.max(inputs.len());
        let mut kept = 0;
        while kept < draft.len() && argmax(&rows[kept]) == draft[kept] {
            kept += 1;
        }
        stats.accepted += kept;
        cache.truncate(&core.cfg, base + 1 + kept);
        let mut done = false;
        for &d in &draft[..kept] {
            on_token(d);
            if stop.contains(&d) {
                done = true;
                break;
            }
            out.push(d);
            context.push(d);
            if out.len() == max_new {
                done = true;
                break;
            }
        }
        if done {
            break;
        }
        pending = argmax(&rows[kept]);
    }
    Ok((out, stats))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::backend::{SprayConfig, SprayedBackend};
    use crate::tiny_llm::{synthetic_model, ClearBackend, QuantLinear};
    use dragons_breath_core::security::SecurityTier;

    fn cfg() -> SprayConfig {
        let mut c = SprayConfig::default();
        c.tier = SecurityTier::TestFast;
        c.loss = 0.25;
        c.byzantine = 0.10;
        c
    }

    #[test]
    fn batched_pass_equals_feeding_tokens_one_by_one() {
        let (core, qw) = synthetic_model();
        let mut lin = QuantLinear { weights: &qw, backend: ClearBackend::new(&qw) };
        let tokens = [3u32, 9, 14, 2, 30];
        let mut a = KvCache::new(&core.cfg);
        let mut one_by_one = Vec::new();
        for &t in &tokens {
            one_by_one.push(core.step(&mut lin, &mut a, t, true).unwrap().unwrap());
        }
        let mut b = KvCache::new(&core.cfg);
        let batch = core.causal_step_batch(&mut lin, &mut b, &tokens, true, None).unwrap();
        assert_eq!(batch, one_by_one);
        // A batch continuing from a non-empty cache, then rolled back, is also identical.
        let mut c = KvCache::new(&core.cfg);
        core.causal_step_batch(&mut lin, &mut c, &tokens[..2], false, None).unwrap();
        let rest = core.causal_step_batch(&mut lin, &mut c, &tokens[2..], true, None).unwrap();
        assert_eq!(rest, one_by_one[2..]);
        c.truncate(&core.cfg, 2);
        let again = core.causal_step_batch(&mut lin, &mut c, &tokens[2..], true, None).unwrap();
        assert_eq!(again, rest);
    }

    fn reference(core: &LlamaCore, qw: &crate::tiny_llm::QuantWeights, prompt: &[u32], n: usize) -> Vec<u32> {
        let mut clear = QuantLinear { weights: qw, backend: ClearBackend::new(qw) };
        core.generate(&mut clear, prompt, n, &[], |_, _| {}).unwrap()
    }

    #[test]
    fn speculation_reproduces_greedy_decoding_for_any_drafter() {
        let (core, qw) = synthetic_model();
        let prompt = [3u32, 9, 14];
        let want = reference(&core, &qw, &prompt, 12);
        let mut clear = QuantLinear { weights: &qw, backend: ClearBackend::new(&qw) };
        for k in [1, 2, 4, 8] {
            let mut ng = NgramDrafter { max_ngram: 3 };
            let (got, _) = speculative_sprayed_generate(&core, &mut clear, &prompt, 12, &[], k, &mut ng, |_| {}).unwrap();
            assert_eq!(got, want, "ngram k={k}");
            // A drafter that is wrong everywhere.
            let junk = ScriptedDrafter { prompt_len: 3, script: vec![39; 12] };
            let (got, st) = speculative_sprayed_generate(&core, &mut clear, &prompt, 12, &[], k, &mut { junk }, |_| {}).unwrap();
            assert_eq!(got, want, "junk k={k}");
            if !want.contains(&39) {
                assert_eq!(st.accepted, 0);
                assert_eq!(st.rounds, 1 + (want.len() - 1), "no acceptance means one round per token");
            }
        }
        // Stop tokens end the run exactly where token-by-token decoding ends it.
        let stop = [want[5]];
        let mut clear2 = QuantLinear { weights: &qw, backend: ClearBackend::new(&qw) };
        let seq = core.generate(&mut clear2, &prompt, 12, &stop, |_, _| {}).unwrap();
        let script = ScriptedDrafter { prompt_len: 3, script: want.clone() };
        let (got, _) = speculative_sprayed_generate(&core, &mut clear2, &prompt, 12, &stop, 8, &mut { script }, |_| {}).unwrap();
        assert_eq!(got, seq);
    }

    #[test]
    fn sprayed_speculation_corrects_a_wrong_draft_in_one_pass_and_saves_rounds() {
        let (core, qw) = synthetic_model();
        let prompt = [3u32, 9, 14];
        let n = 12;
        let want = reference(&core, &qw, &prompt, n);

        // Token-by-token through the sprayed fleet.
        let mut seq = QuantLinear { weights: &qw, backend: SprayedBackend::new_simulated(&qw, cfg()) };
        let seq_ids = core.generate(&mut seq, &prompt, n, &[], |_, _| {}).unwrap();
        assert_eq!(seq_ids, want);
        let seq_calls = seq.backend.stats().calls;

        // The drafter is right except for one deliberately wrong token.
        let mut script = want.clone();
        let wrong_at = 6;
        script[wrong_at] = (want[wrong_at] + 1) % core.cfg.vocab as u32;
        let mut spec = QuantLinear { weights: &qw, backend: SprayedBackend::new_simulated(&qw, cfg()) };
        let mut drafter = ScriptedDrafter { prompt_len: prompt.len(), script };
        let (ids, st) = speculative_sprayed_generate(&core, &mut spec, &prompt, n, &[], 8, &mut drafter, |_| {}).unwrap();
        assert_eq!(ids, want, "the wrong draft token was replaced by the target token");
        assert!(st.accepted >= wrong_at - 1, "{st:?}");
        assert!(st.rounds < n, "fewer batched passes than tokens: {st:?}");
        let spec_calls = spec.backend.stats().calls;
        assert_eq!(spec_calls, st.rounds * 2 * 7, "every pass sprays each of 14 projections once");
        assert_eq!(seq_calls, (prompt.len() + n - 1) * 2 * 7, "sequential: one pass per prompt token, then one per fed-back token");
        assert!(spec_calls < seq_calls);
        assert_eq!(spec.backend.stats().honest_blamed, 0);
    }
}
