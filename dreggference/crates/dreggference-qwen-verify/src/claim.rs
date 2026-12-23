// SPDX-License-Identifier: AGPL-3.0-or-later
//! ERC-8551 claims about bridge withdrawals, established by a 24-layer receipt.
//!
//! The gate's snapshot fixes the prompt: the amount's share of the free balance and whether the
//! recipient is new become the last two words of a sixteen-token request whose other tokens are
//! constant, so there is one request per withdrawal and nothing for a tokenizer to decide. The
//! model's greedy next token is the ruling: `" safe"` or `" fraud"`. Any other token is no ruling,
//! and the action is left to the gate's fallback.
//!
//! Four requests are all this policy can make, and the integer model answers `" fraud"` to one of
//! them, a huge payment to a new recipient. That is a table a contract could hold. What the receipt
//! shows is that a committed model gave the answer to the gate's own question about this action; a
//! screen worth its proof needs a longer window than sixteen tokens.
//!
//! Every commitment is recomputed here from what the receipt's verifier reads. `context` is not
//! something a language model evaluates, so the receipt carries it another way: its online tree
//! nonce, which precedes every challenge and enters every online leaf, must be the hash of the
//! claim's fixed fields under a salt given in the evidence. A receipt made for one action does not
//! verify for another.
//!
//! Ledger, gate and recipient are ABI words, so a gate need not be a contract of the EVM: a 20-byte
//! address is padded on the left ([`evm_address`]), and a Solana address is all 32 bytes. The EVM
//! gate and `panzk_zkvm::solana_squared::qwen_gate` pose one request and take the same receipts.

use crate::ext10::Digest400;
use crate::luts::PublicLuts;
use crate::receipt::{
    verify_full_24l_qwen35_receipt, Full24LayerQwen35Receipt, WeightModelRoot24L,
    FULL_24L_EXPECTED_INTERACTIVE_ROUNDS, FULL_24L_SEQ_LEN,
};
use crate::whir::{ONLINE_WHIR_STAGES, PUBLIC_WEIGHT_WHIR_STAGES};
use alloc::{format, string::String, vec::Vec};
use sha3::{Digest, Keccak256};

pub type Word = [u8; 32];

pub fn keccak(parts: &[&[u8]]) -> Word {
    let mut h = Keccak256::new();
    for p in parts {
        h.update(p);
    }
    h.finalize().into()
}

/// `v` as an ABI word.
pub fn uint(v: u128) -> Word {
    let mut w = [0u8; 32];
    w[16..].copy_from_slice(&v.to_be_bytes());
    w
}

/// An EVM address as an ABI word.
pub fn evm_address(a: &[u8; 20]) -> Word {
    let mut w = [0u8; 32];
    w[12..].copy_from_slice(a);
    w
}

/// `InferenceClaims.InferenceClaim`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct InferenceClaim {
    pub model: Word,
    pub input: Word,
    pub output: Word,
    pub policy: Word,
    pub context: Word,
}

impl InferenceClaim {
    /// `InferenceClaims.hashClaim`: the EIP-712 struct hash.
    pub fn digest(&self) -> Word {
        let ty = keccak(&[b"InferenceClaim(bytes32 modelCommitment,bytes32 inputCommitment,bytes32 outputCommitment,bytes32 policyCommitment,bytes32 context)"]);
        keccak(&[
            &ty,
            &self.model,
            &self.input,
            &self.output,
            &self.policy,
            &self.context,
        ])
    }
}

/// `InferenceClaims.actionContext`.
pub fn action_context(chain: &Word, consumer: &Word, action_id: &Word) -> Word {
    let ty =
        keccak(&[b"InferenceActionContext(uint256 chainId,address consumer,bytes32 actionId)"]);
    keccak(&[&ty, chain, consumer, action_id])
}

/// `AssuranceClass`, as far as this crate can establish one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum AssuranceClass {
    Unverified = 0,
    ValidityProof = 1,
}

/// A queued withdrawal, with what the gate snapshots when it is queued
/// (`Dreggference.Evm.Erc8551ActionGate`, `queueC`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Withdrawal {
    /// The ledger the gate is on: an EVM chain's id, or the address that names another ledger.
    pub chain: Word,
    pub gate: Word,
    pub id: Word,
    pub recipient: Word,
    /// In units of which one native coin has 10^18: wei on an EVM chain. A gate on a ledger with
    /// coarser units scales them (a lamport is 10^9).
    pub amount: u128,
    /// The gate's balance less what it already owes to open withdrawals.
    pub free_balance: u128,
    /// Whether the gate has never paid this recipient.
    pub new_recipient: bool,
}

/// A withdrawal of at least one part in `HUGE_DIVISOR` of the free balance is `huge`.
const HUGE_DIVISOR: u128 = 10;

// The request `Payments: tiny old safe, huge new fraud, huge old safe, {tiny|huge} {old|new}`.
const PAYMENTS: u32 = 84624;
const COLON: u32 = 25;
const TINY: u32 = 13280;
const HUGE: u32 = 6552;
const OLD: u32 = 2235;
const NEW: u32 = 491;
const SAFE: u32 = 5902;
const FRAUD: u32 = 15649;
const COMMA: u32 = 11;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ruling {
    Clean,
    Suspicious,
}

impl Ruling {
    /// The ruling a token is, if it is one.
    pub fn of_token(t: u32) -> Option<Self> {
        match t {
            SAFE => Some(Self::Clean),
            FRAUD => Some(Self::Suspicious),
            _ => None,
        }
    }

    /// The output bytes the gate's `settleAction` takes. They are one byte long, and the policy says
    /// the output is one token.
    pub fn output(self) -> [u8; 1] {
        [match self {
            Self::Clean => 1,
            Self::Suspicious => 2,
        }]
    }
}

impl Withdrawal {
    pub fn context(&self) -> Word {
        action_context(&self.chain, &self.gate, &self.id)
    }

    /// The input commitment the gate stores: keccak256 of four 32-byte big-endian words, the
    /// recipient, the amount, the free balance and the new-recipient flag, with no offsets or lengths.
    pub fn input_commitment(&self) -> Word {
        keccak(&[
            &self.recipient,
            &uint(self.amount),
            &uint(self.free_balance),
            &uint(self.new_recipient as u128),
        ])
    }

    /// The request, a function of the snapshot under the policy.
    pub fn prompt(&self) -> [u32; FULL_24L_SEQ_LEN] {
        let huge = self.amount >= self.free_balance.div_ceil(HUGE_DIVISOR);
        [
            PAYMENTS, COLON,
            TINY, OLD, SAFE, COMMA,
            HUGE, NEW, FRAUD, COMMA,
            HUGE, OLD, SAFE, COMMA,
            if huge { HUGE } else { TINY },
            if self.new_recipient { NEW } else { OLD },
        ]
    }
}

/// The screening service a gate pins for a configuration epoch: one committed checkpoint under one
/// policy.
pub struct Screen {
    model_root: WeightModelRoot24L,
    luts: PublicLuts,
    lut_digest: Digest400,
    model: Word,
    policy: Word,
}

impl Screen {
    pub fn new(model_root: WeightModelRoot24L) -> Self {
        let luts = PublicLuts::new();
        let lut_digest = luts.digest();
        Self {
            model: model_commitment(&model_root, &lut_digest),
            policy: policy_commitment(&lut_digest),
            model_root,
            luts,
            lut_digest,
        }
    }

    /// The same policy over another checkpoint. The public tables, which take most of the time of
    /// [`Screen::new`] to compute and hash, are kept.
    pub fn for_model(self, model_root: WeightModelRoot24L) -> Self {
        Self {
            model: model_commitment(&model_root, &self.lut_digest),
            model_root,
            ..self
        }
    }

    pub fn model_commitment(&self) -> Word {
        self.model
    }

    pub fn policy_commitment(&self) -> Word {
        self.policy
    }

    pub fn claim(&self, w: &Withdrawal, ruling: Ruling) -> InferenceClaim {
        InferenceClaim {
            model: self.model,
            input: w.input_commitment(),
            output: keccak(&[&ruling.output()]),
            policy: self.policy,
            context: w.context(),
        }
    }

    /// The online tree nonce a prover must use for `w`. `salt` is 32 fresh random bytes; they keep
    /// the nonce as unpredictable as an unbound one.
    pub fn bound_nonce(&self, w: &Withdrawal, salt: &Word) -> Word {
        keccak(&[
            b"dreggference/qwen35-24l/bound-nonce/v1",
            &self.model,
            &w.input_commitment(),
            &self.policy,
            &w.context(),
            salt,
        ])
    }

    /// Checks `salt || receipt` against the withdrawal and returns the model's token.
    pub fn token(&self, w: &Withdrawal, evidence: &[u8]) -> Result<u32, String> {
        let (salt, receipt) = evidence
            .split_first_chunk::<32>()
            .ok_or("evidence has no salt")?;
        let r = Full24LayerQwen35Receipt::from_bytes(receipt)?;
        if r.online_tree_nonce != self.bound_nonce(w, salt) {
            return Err("receipt was made for another claim".into());
        }
        verify_full_24l_qwen35_receipt(&self.luts, &self.model_root, &w.prompt(), &r)?;
        Ok(r.emitted_next_token_id)
    }

    /// Checks `salt || receipt` against the withdrawal and returns the model's ruling.
    pub fn rule(&self, w: &Withdrawal, evidence: &[u8]) -> Result<Ruling, String> {
        let t = self.token(w, evidence)?;
        Ruling::of_token(t).ok_or_else(|| format!("token {t} is no ruling"))
    }

    /// `IInferenceVerifier.verifyInference`: rebuilds the claim from the withdrawal and the receipt
    /// and compares its digest with the caller's.
    pub fn verify_inference(
        &self,
        claim_digest: &Word,
        w: &Withdrawal,
        evidence: &[u8],
    ) -> (bool, AssuranceClass) {
        match self.rule(w, evidence) {
            Ok(r) if self.claim(w, r).digest() == *claim_digest => {
                (true, AssuranceClass::ValidityProof)
            }
            _ => (false, AssuranceClass::Unverified),
        }
    }
}

/// keccak256 of four 32-byte words: the keccak256 hashes of the system's name, the inner verifier's
/// name, the serialized weight root and the digest of the public tables.
fn model_commitment(root: &WeightModelRoot24L, luts: &Digest400) -> Word {
    let mut native = Vec::new();
    root.write_to(&mut native);
    keccak(&[
        &keccak(&[b"dreggference/qwen35-0.8b-base/24l"]),
        &keccak(&[b"QW35F24X/QW35-FULL24L-AUDIT-EXT10-V2"]),
        &keccak(&[&native]),
        &keccak(&[luts]),
    ])
}

/// Everything the verifier fixes besides the weights: the tables, the opening schedules, the round
/// count of the soundness ledger, the decoding rule, the request layout and the ruling map.
fn policy_commitment(luts: &Digest400) -> Word {
    let mut b = Vec::from(&b"dreggference/bridge-screen/v1;greedy;least-index;tokens-in=16;tokens-out=1;clean=1;suspicious=2"[..]);
    b.extend_from_slice(luts);
    for s in PUBLIC_WEIGHT_WHIR_STAGES.iter().chain(&ONLINE_WHIR_STAGES) {
        for v in [s.0, s.1, s.2, FULL_24L_EXPECTED_INTERACTIVE_ROUNDS] {
            b.extend_from_slice(&(v as u32).to_be_bytes());
        }
    }
    b.extend_from_slice(&HUGE_DIVISOR.to_be_bytes());
    for t in [PAYMENTS, COLON, TINY, HUGE, OLD, NEW, SAFE, FRAUD, COMMA] {
        b.extend_from_slice(&t.to_be_bytes());
    }
    keccak(&[&b])
}

#[cfg(test)]
mod tests {
    use super::*;

    fn hex(b: &[u8]) -> String {
        b.iter().map(|x| format!("{x:02x}")).collect()
    }

    /// The vector and type hashes published in the ERC's "Test Cases" and specification.
    #[test]
    fn claim_digest_matches_the_erc() {
        let w = |v| uint(v);
        let c = InferenceClaim {
            model: w(1),
            input: w(2),
            output: w(3),
            policy: w(4),
            context: w(0),
        };
        assert_eq!(
            hex(&c.digest()),
            "17a7b7af8c89505f5ab74c6233a7fc4d862ac9df4fa5e6986bb7d7caf56b6852"
        );
        assert_eq!(
            hex(&keccak(&[
                b"InferenceActionContext(uint256 chainId,address consumer,bytes32 actionId)"
            ])),
            "015b102bd856f6d3a94667ac45a2c60699ccf5663753c43a4cd05e57395bfb31"
        );
    }
}
