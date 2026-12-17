//! A whole public generation as signed replay receipts. Both draw nonces of
//! every step come from the caller, so nothing in a receipt is the worker's
//! to choose: the same weights, prompt, temperature, lease and nonces give
//! the same bytes before the signature. A holder of the weights recomputes
//! each step and compares the receipt whole. A reader without them can
//! still open a receipt under the worker's key and read what it signs.
use super::{
    super::replay, compute, BonsaiGgufModel, BonsaiModelState, InferenceError, Pin, Receipt,
    StapledStepChain, Word,
};
use crate::{
    bonsai_engine::engine_err, receipt_pq::ReceiptPqKey,
    verifiable_math::stapled_prompt_digest_for_tokens,
};
use dreggference_wire::mldsa44::MLDSA44_PK_LEN;

/// The pin of `model` under the paid service's run configuration: the plan
/// a receipt of its steps names, and the commitment to its packed weights.
pub fn pin_of(model: &BonsaiGgufModel) -> Result<Pin, InferenceError> {
    let (plan, _, commitment) = replay::prepare_worker(model, &crate::paid_service::config())?;
    Ok(Pin {
        plan,
        model: commitment,
    })
}

/// What one receipt signs, for a reader who has only checked its signature.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Signed {
    pub pin: Pin,
    pub lease: Word,
    pub prompt: Word,
    pub step: u64,
    pub chain: Word,
    pub temperature: u32,
    pub client_nonce: Word,
    pub server_nonce: Word,
    pub token: u32,
}

/// Open `bytes` under `worker`. An error means the length, magic or
/// signature is wrong.
pub fn read(bytes: &[u8], worker: &[u8; MLDSA44_PK_LEN]) -> Result<Signed, InferenceError> {
    let r = Receipt::open(bytes, worker)?;
    Ok(Signed {
        pin: Pin {
            plan: r.plan,
            model: r.model,
        },
        lease: r.lease,
        prompt: r.prompt,
        step: r.step,
        chain: r.chain,
        temperature: r.temperature,
        client_nonce: r.client_nonce,
        server_nonce: r.server_nonce,
        token: r.token,
    })
}

/// The digest a run's receipts carry for `prompt`, and its step chain
/// before the first token.
pub fn chain_of(prompt: &[u32]) -> StapledStepChain {
    StapledStepChain::new(stapled_prompt_digest_for_tokens(prompt))
}

/// One public run: these weights under this pin, read from `prompt`.
pub struct OpenRun<'a> {
    pub model: &'a BonsaiGgufModel,
    pub pin: Pin,
    pub prompt: &'a [u32],
    pub temperature: u32,
    pub lease: Word,
}

impl OpenRun<'_> {
    fn start(&self) -> Result<BonsaiModelState, InferenceError> {
        let vocab = self.model.config.vocab_size;
        if self.prompt.is_empty() || self.prompt.iter().any(|&t| t as usize >= vocab) {
            return Err(engine_err("empty prompt or token outside the vocabulary"));
        }
        Ok(BonsaiModelState::new_for_model(
            self.model,
            crate::paid_service::config().chunk_buf_config(),
        ))
    }

    // Step `step` reads the prompt, every later one the token before it.
    fn steps<T>(
        &self,
        count: usize,
        draw: impl Fn(u64) -> (Word, Word),
        mut each: impl FnMut(usize, Receipt) -> Result<(u32, T), InferenceError>,
    ) -> Result<Vec<T>, InferenceError> {
        let mut state = self.start()?;
        let mut chain = chain_of(self.prompt);
        let mut input = self.prompt.to_vec();
        let mut out = Vec::with_capacity(count);
        for index in 0..count {
            let (client, server) = draw(index as u64);
            let receipt = compute(
                &self.pin,
                self.model,
                &mut state,
                &input,
                &chain,
                self.temperature,
                client,
                server,
                self.lease,
            )?;
            let step = receipt.step;
            let (token, kept) = each(index, receipt)?;
            chain.advance(step, token);
            input = vec![token];
            out.push(kept);
        }
        Ok(out)
    }

    /// The worker's side: generate `count` tokens and sign each step.
    pub fn issue(
        &self,
        count: usize,
        draw: impl Fn(u64) -> (Word, Word),
        key: &ReceiptPqKey,
    ) -> Result<(Vec<u32>, Vec<Vec<u8>>), InferenceError> {
        let signed = self.steps(count, draw, |_, receipt| {
            Ok((receipt.token, (receipt.token, receipt.seal(key)?)))
        })?;
        Ok(signed.into_iter().unzip())
    }

    /// The side of a holder of the weights: recompute every step of
    /// `receipts` and compare each receipt whole, including the boundary and
    /// logit digests no other reader can check. `Err((index, _))` names the
    /// first receipt that is not what these weights give.
    pub fn recompute(
        &self,
        receipts: &[Vec<u8>],
        worker: &[u8; MLDSA44_PK_LEN],
        draw: impl Fn(u64) -> (Word, Word),
    ) -> Result<Vec<u32>, (usize, InferenceError)> {
        let mut at = 0;
        self.steps(receipts.len(), draw, |index, expected| {
            at = index;
            if Receipt::open(&receipts[index], worker)? != expected {
                return Err(engine_err("receipt forward mismatch"));
            }
            Ok((expected.token, expected.token))
        })
        .map_err(|e| (at, e))
    }
}

/// The receipt `bytes` signing `token` instead, under the same key: what a
/// worker who reports a token the weights do not give would publish.
#[cfg(test)]
pub fn resigned_with_token(bytes: &[u8], key: &ReceiptPqKey, token: u32) -> Vec<u8> {
    super::changed(bytes, key, |r| r.token = token)
}
