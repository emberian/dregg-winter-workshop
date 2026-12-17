//! Verifier-only payout transition. The caller authenticates the operator's
//! signature over claim, response and expected terminal pin before publication.
//! Spend markers are public replay identifiers; associating one with this
//! receipt remains the operator wallet's signed assertion, not host decryption.
use super::{codec, tier, Result, quote};
use dreggference_sdk::dreggfi_router::{ChainDomain, ChainShieldedPool};
use dreggference_wire::{
    pool5::{pool5_spend_binding, Pool5SpendPublic},
    pool5_payword::PAYWORD_SETTLE_MODE_TICKS,
};
use panzk_passkey_wasm::pool5::{verify_pool5_proof, Pool5DepthMode};
use std::io::Read;

fn word(input: &mut &[u8]) -> Result<[u8; 32]> {
    let mut bytes = [0; 32];
    input.read_exact(&mut bytes)?;
    Ok(bytes)
}

/// Verify both proofs against the exact candidate head. No custody or wallet
/// material is loaded. Only a successfully checked candidate can be published.
/// `expiry` is the channel expiry of the host's own retained reservation.
pub(super) fn apply(
    mut pool: ChainShieldedPool,
    nf: [u8; 32],
    due: u64,
    expiry: u64,
    claim_bytes: &[u8],
    response: &[u8],
) -> Result<(ChainShieldedPool, [u8; 32])> {
    const MAX_RECORD: usize = 16 << 20;
    if due == 0
        || claim_bytes.is_empty()
        || claim_bytes.len() > MAX_RECORD
        || response.len() <= 160
        || response.len() > MAX_RECORD
    {
        return Err("missing, oversized or zero payout".into());
    }
    pool = claim_only(pool, nf, due, expiry, claim_bytes)?;
    let balance = pool
        .vault_balance(&quote())
        .checked_sub(due)
        .ok_or("vault overdraft")?;
    let candidate = &mut pool;
    let statement = verified_exit(candidate, due, response)?;
    candidate
        .apply_spend_transition(&statement)
        .map_err(|e| format!("payout spend refused: {e:?}"))?;
    let (bytes, terminal) = candidate.export_ledger()?;
    let mut reopened = ChainShieldedPool::reopen_ledger(&bytes, terminal)?;
    if !reopened.is_nullifier_spent(&nf)
        || !reopened.is_nullifier_spent(&statement.nf0)
        || !reopened.is_nullifier_spent(&statement.nf1)
        || reopened.vault_balance(&quote()) != balance
        || reopened.apply_spend_transition(&statement).is_ok()
        || reopened.export_ledger()?.1 != terminal
    {
        return Err("unexpected payout terminal effects".into());
    }
    Ok((pool, terminal))
}

/// Both modes require the same checked claim before any terminal action.
pub(super) fn claim_only(
    mut pool: ChainShieldedPool,
    nf: [u8; 32],
    due: u64,
    expiry: u64,
    claim_bytes: &[u8],
) -> Result<ChainShieldedPool> {
    if due == 0 || claim_bytes.is_empty() || claim_bytes.len() > 16 << 20 {
        return Err("missing or oversized claim".into());
    }
    let net = super::net();
    let domain = ChainDomain::Solana {
        cluster_genesis: net.domain.genesis,
        program_id: net.domain.program,
        pool_id: net.domain.pool_id,
    };
    if pool.chain() != domain {
        return Err("unexpected payout domain".into());
    }
    let claim = codec::parse(claim_bytes)?;
    let s = &claim.stmt;
    let before = pool.vault_balance(&quote());
    before.checked_sub(due).ok_or("vault overdraft")?;
    if s.nf != nf
        || pool.is_nullifier_spent(&nf)
        || s.pool_scope != pool.pool_scope()
        || s.pool_root != pool.current_root()
        || s.settle_mode != PAYWORD_SETTLE_MODE_TICKS
        || s.expiry_slot != expiry
        || s.payee_proceeds_cm == [0; 32]
    {
        return Err("claim differs from current payout authority".into());
    }
    let count = 1 + usize::from(s.payer_refund_cm != [0; 32]);
    if claim.envelopes.len() != count {
        return Err("unexpected payout deliveries".into());
    }
    let candidate = &mut pool;
    let first = candidate.tree().len();
    let append = candidate
        .settle_payword(
            s,
            &claim.proof,
            tier(),
            // The ordered ledger settles the claim at the network slot,
            // which must still precede the channel expiry.
            net.fresh()?,
            [79; 32],
            [80; 32],
            claim.envelopes,
        )
        .map_err(|e| format!("payout claim refused: {e:?}"))?;
    if append != (first, count)
        || !candidate.is_nullifier_spent(&nf)
        || candidate.leaf_commitment(first.into()) != Some(s.payee_proceeds_cm)
        || (count == 2 && candidate.leaf_commitment((first + 1).into()) != Some(s.payer_refund_cm))
        || candidate.vault_balance(&quote()) != before
    {
        return Err("unexpected payout claim effects".into());
    }
    Ok(pool)
}

pub(super) fn verified_exit(
    candidate: &ChainShieldedPool,
    due: u64,
    response: &[u8],
) -> Result<Pool5SpendPublic> {
    if due == 0 || response.len() <= 160 || response.len() > 16 << 20 {
        return Err("missing, oversized or zero withdrawal".into());
    }
    let mut proof = response;
    let statement = Pool5SpendPublic {
        pool_root: candidate.current_root(),
        pool_scope: candidate.pool_scope(),
        nf0: word(&mut proof)?,
        nf1: word(&mut proof)?,
        cm_out: [word(&mut proof)?, word(&mut proof)?, word(&mut proof)?],
        pub_asset: quote(),
        pub_out: due,
        binding: pool5_spend_binding(&[1; 32], &[3; 32], &[81; 32], &[82; 32], 0, &[0; 32]),
    };
    verify_pool5_proof(
        Pool5DepthMode::ProductionD12,
        &statement,
        tier(),
        tier(),
        proof,
    )?;
    Ok(statement)
}
