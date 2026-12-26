//! One signed step for readers who hold the named weights. The signature
//! identifies the operator. Only full local computation authorizes payment.
//! The paid service names the plan and weights of its market's registration.
//! An open run names whichever pair its caller pinned.
use super::super::{
    engine_err, BonsaiGgufModel, BonsaiModelState, InferenceError, StapledReplayVerifier,
    StapledStepChain,
};
use super::{replay, VrfServerCommitment};
use crate::{
    receipt_pq::ReceiptPqKey,
    verifiable_math::{quantize_logits_to_vrf_probs, stapled_vrf_binding_digest},
};
use bonsai_model::four_russians_sumcheck::{prove_vrf_inverse_cdf, ProbMerkleSumTree};
use dreggference_wire::mldsa44::{mldsa44_verify, MLDSA44_PK_LEN, MLDSA44_SIG_LEN};
use serde::{Deserialize, Serialize};
type Word = [u8; 32];
pub(super) type Identity = ([u8; MLDSA44_PK_LEN], Word);
pub(super) const MAGIC: &[u8; 8] = b"DRGRPL01";
const CONTEXT: &[u8] = b"dreggference/registered-signed-replay/v1";

/// The execution plan and weight commitment a receipt names.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Pin {
    pub plan: Word,
    pub model: Word,
}

// Fixed-width bincode fields, little endian. The signer is independently
// pinned by the accepted reservation, never selected by this message.
#[derive(Serialize, Deserialize, PartialEq)]
struct Receipt {
    plan: Word,
    model: Word,
    lease: Word,
    prompt: Word,
    step: u64,
    chain: Word,
    temperature: u32,
    client_nonce: Word,
    server_nonce: Word,
    boundaries: Word,
    logits: Word,
    token: u32,
}
const BODY: usize = 8 + 9 * 32 + 8 + 4 + 4;
impl Receipt {
    fn seal(&self, key: &ReceiptPqKey) -> Result<Vec<u8>, InferenceError> {
        let mut bytes = Vec::with_capacity(BODY + MLDSA44_SIG_LEN);
        bytes.extend_from_slice(MAGIC);
        bincode::serialize_into(&mut bytes, self).map_err(|e| engine_err(e.to_string()))?;
        if bytes.len() != BODY {
            return Err(engine_err("unexpected signed replay length"));
        }
        let signature = key
            .sign_message(&bytes, CONTEXT)
            .ok_or_else(|| engine_err("receipt signing failed"))?;
        bytes.extend_from_slice(&signature);
        Ok(bytes)
    }
    fn open(bytes: &[u8], key: &[u8; MLDSA44_PK_LEN]) -> Result<Self, InferenceError> {
        if bytes.len() != BODY + MLDSA44_SIG_LEN || !bytes.starts_with(MAGIC) {
            return Err(engine_err("expected fixed signed replay receipt"));
        }
        let (body, sig) = bytes.split_at(BODY);
        if !mldsa44_verify(key, body, CONTEXT, sig.try_into().unwrap()) {
            return Err(engine_err("wrong receipt signature"));
        }
        bincode::deserialize(&body[MAGIC.len()..]).map_err(|e| engine_err(e.to_string()))
    }
    fn check(
        &self,
        pin: &Pin,
        chain: &StapledStepChain,
        temp: u32,
        challenge: Word,
        lease: Word,
    ) -> Result<(), InferenceError> {
        if self.plan != pin.plan || self.model != pin.model {
            return Err(engine_err("receipt model mismatch"));
        }
        if self.prompt != chain.prompt_digest() {
            return Err(engine_err("receipt prompt mismatch"));
        }
        if self.lease != lease
            || self.step != chain.steps_taken()
            || self.chain != chain.digest()
            || self.temperature != temp
            || self.client_nonce != challenge
        {
            return Err(engine_err("receipt lease, challenge or step mismatch"));
        }
        Ok(())
    }
}
// Neither signatures nor other prover-chosen bytes enter the draw.
#[allow(clippy::too_many_arguments)]
fn compute(
    pin: &Pin,
    model: &BonsaiGgufModel,
    state: &mut BonsaiModelState,
    input: &[u32],
    chain: &StapledStepChain,
    temp: u32,
    challenge: Word,
    secret: Word,
    lease: Word,
) -> Result<Receipt, InferenceError> {
    let (values, logits, boundaries) = replay::receipt_forward(model, state, input)?;
    let token = draw_token(pin, chain, temp, challenge, secret, &values)?;
    Ok(Receipt {
        plan: pin.plan,
        model: pin.model,
        lease,
        prompt: chain.prompt_digest(),
        step: chain.steps_taken(),
        chain: chain.digest(),
        temperature: temp,
        client_nonce: challenge,
        server_nonce: secret,
        boundaries,
        logits,
        token,
    })
}

fn draw_token(
    pin: &Pin,
    chain: &StapledStepChain,
    temp: u32,
    challenge: Word,
    secret: Word,
    values: &[f32],
) -> Result<u32, InferenceError> {
    let probabilities = quantize_logits_to_vrf_probs(values, temp).map_err(engine_err)?;
    let tree = ProbMerkleSumTree::build(&probabilities)
        .map_err(|e| engine_err(format!("receipt distribution: {e:?}")))?;
    let binding = stapled_vrf_binding_digest(&pin.model, &chain.digest(), temp);
    let draw = prove_vrf_inverse_cdf(
        &tree,
        challenge,
        VrfServerCommitment::commit(&secret),
        secret,
        binding,
        chain.steps_taken(),
    )
    .map_err(|e| engine_err(format!("receipt draw: {e:?}")))?;
    Ok(draw.token_id as u32)
}

#[allow(clippy::too_many_arguments)]
pub(super) fn issue(
    pin: &Pin,
    model: &BonsaiGgufModel,
    state: &mut BonsaiModelState,
    input: &[u32],
    chain: &StapledStepChain,
    temp: u32,
    challenge: Word,
    secret: Word,
    lease: Word,
    key: &ReceiptPqKey,
) -> Result<(u32, Vec<u8>), InferenceError> {
    let receipt = compute(
        pin, model, state, input, chain, temp, challenge, secret, lease,
    )?;
    Ok((receipt.token, receipt.seal(key)?))
}

pub(super) fn retry(
    pin: &Pin,
    bytes: &[u8],
    chain: &StapledStepChain,
    temp: u32,
    challenge: Word,
    lease: Word,
    key: &ReceiptPqKey,
) -> Result<u32, InferenceError> {
    let receipt = Receipt::open(bytes, key.pk())?;
    receipt.check(pin, chain, temp, challenge, lease)?;
    Ok(receipt.token)
}

pub(super) struct Checked {
    pub(super) bytes: Vec<u8>,
    step: u64,
    token: u32,
}
impl Checked {
    pub(super) fn payment(&self) -> (u64, u32) {
        (self.step, self.token)
    }
}

/// `plan` is the buyer meter's own plan digest. With the commitment of the
/// buyer's verifier it is the pin that a paid receipt must name.
pub(super) fn verify(
    replay: &mut StapledReplayVerifier<'_>,
    identity: &Identity,
    plan: Word,
    temp: u32,
    challenge: Word,
    commit: VrfServerCommitment,
    bytes: Vec<u8>,
) -> Result<Checked, InferenceError> {
    if replay.poisoned {
        return Err(engine_err("invalid registered replay state"));
    }
    let pin = Pin {
        plan,
        model: replay.committed.model_commitment(),
    };
    let r = Receipt::open(&bytes, &identity.0)?;
    r.check(&pin, &replay.chain, temp, challenge, identity.1)?;
    if !commit.verify_opening(&r.server_nonce) {
        return Err(engine_err("receipt draw commitment mismatch"));
    }
    replay.poisoned = true;
    let expected = compute(
        &pin,
        replay.committed.model,
        &mut replay.state,
        &replay.pending_input,
        &replay.chain,
        temp,
        challenge,
        r.server_nonce,
        identity.1,
    )?;
    if expected != r {
        return Err(engine_err("receipt forward mismatch"));
    }
    replay.chain.advance(r.step, r.token);
    replay.pending_input = vec![r.token];
    replay.poisoned = false;
    Ok(Checked {
        bytes,
        step: r.step,
        token: r.token,
    })
}

#[cfg(test)]
fn changed(bytes: &[u8], key: &ReceiptPqKey, alter: impl FnOnce(&mut Receipt)) -> Vec<u8> {
    let mut r = Receipt::open(bytes, key.pk()).unwrap();
    alter(&mut r);
    r.seal(key).unwrap()
}
#[cfg(test)]
mod refusal;

pub mod open;
pub mod sparse;
