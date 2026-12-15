// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Ordered bilateral, fee-free shielded swaps. Each side proves a *single* spend.
//! The quoted output commitment is checked privately by its intended recipient.
//! Each leg pins one one-shot nullifier across all funding revisions.

use super::{
    keccak256_hash, ExecutePool5JoinSplitArgs, Pool5JoinSplitPublic, Pool5JoinSplitRelayerTerms,
};

const DOMAIN: &[u8] = b"DRGPOOL5/SOL/RFQ/v2";

/// Only the payment and order nullifier are shared across revisions.
/// Every other field is still bound by the payer's individual statement.
pub fn order(payment: &[u8; 32], nf: &[u8; 32]) -> [u8; 64] {
    let mut out = [0; 64];
    out[..32].copy_from_slice(payment);
    out[32..].copy_from_slice(nf);
    out
}

pub fn capsule(a: &ExecutePool5JoinSplitArgs) -> Option<[u8; 64]> {
    if a.public_withdraw_amount != 0
        || a.relayer_fee != 0
        || a.pub_asset != [0; 32]
        || a.decimals != 0
        || a.cm_out0 == [0; 32]
        || a.nf1 == [0; 32]
        || a.nf0 == a.nf1
    {
        return None;
    }
    Some(order(&a.cm_out0, &a.nf1))
}

/// The last valid slot is inclusive. The caller checks the clock at execution.
/// The consumer recomputes both capsules from the supplied canonical bodies.
pub fn quote(scope: &[u8; 32], expiry: u64, legs: &[[u8; 64]; 2]) -> Option<[u8; 32]> {
    if expiry == 0
        || legs[0][..32] == legs[1][..32]
        || legs[0][32..] == legs[1][32..]
        || legs
            .iter()
            .any(|c| c[..32] == [0; 32] || c[32..] == [0; 32])
    {
        return None;
    }
    const N: usize = DOMAIN.len();
    let mut buf = [0; N + 32 + 8 + 128];
    buf[..N].copy_from_slice(DOMAIN);
    buf[N..N + 32].copy_from_slice(scope);
    buf[N + 32..N + 40].copy_from_slice(&expiry.to_le_bytes());
    buf[N + 40..N + 104].copy_from_slice(&legs[0]);
    buf[N + 104..].copy_from_slice(&legs[1]);
    let pair = keccak256_hash(&buf);
    (pair != *scope && pair != [0; 32]).then_some(pair)
}

/// No public beneficiary or relayer payment. Anyone can sponsor the same proof.
/// The route is specific to this pair. Only the route changes, never the pool
/// scope used for membership and nullifiers.
pub fn terms(pair: &[u8; 32], memo_hash: [u8; 32]) -> Pool5JoinSplitRelayerTerms {
    Pool5JoinSplitRelayerTerms {
        recipient: [0; 32],
        relayer: [0; 32],
        relayer_fee: 0,
        public_withdraw_amount: 0,
        target_chain_scope: *pair,
        memo_hash,
    }
}

/// Reconstruct one single-statement receipt under a recomputed quote.
pub fn statement(
    scope: &[u8; 32],
    pair: &[u8; 32],
    a: &ExecutePool5JoinSplitArgs,
) -> Option<Pool5JoinSplitPublic> {
    if pair == scope || *pair == [0; 32] {
        return None;
    }
    capsule(a)?;
    Some(a.to_public(*scope, terms(pair, a.memo_hash).binding()))
}
