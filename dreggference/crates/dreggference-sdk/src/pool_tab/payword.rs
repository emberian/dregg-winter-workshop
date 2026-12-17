//! D12 PayWord prover for the key a Solana pool registers (the banked PayWord circuit).
use dreggference_wire::{pool5::POOL5_QUAD_DEPTH, pool5_payword::*};
use dsig_solana_wire::{pcs::SolanaSecurityTier, prover::ProvedSlab};

/// Pool and receipt pin of the depth-12 PayWord key as `OP_FREEZE_VK` binds it.
pub fn sbf_key_digest() -> [u8; 32] {
    pool5_payword_d12_vk().1
}

pub fn prove_sbf(
    w: &Pool5PayWordSettleWitness,
    tier: SolanaSecurityTier,
) -> Result<(Pool5PayWordSettlePublic, ProvedSlab), Pool5PayWordError> {
    if w.depth != POOL5_QUAD_DEPTH
        || w.max_steps != POOL5_PAYWORD_DEFAULT_MAX_STEPS
        || !matches!(
            tier,
            SolanaSecurityTier::Everyday80 | SolanaSecurityTier::Standard128
        )
    {
        return Err(Pool5PayWordError::InvalidTerms);
    }
    let (p, trace) = synthesize_pool5_payword_witness(w)?;
    let words: Vec<_> = p
        .public_words()
        .into_iter()
        .enumerate()
        .map(|(i, v)| (i as u16, v))
        .collect();
    let seed = crate::dreggfi_router::draw_os_bytes::<32>()
        .map_err(|_| Pool5PayWordError::VerificationFailed)?;
    let proof = dreggference_wire::pool5_banked::prove_banked_sbf(
        dreggference_wire::pool5_banked::BankedCircuit::PayWord,
        POOL5_QUAD_DEPTH,
        &[&trace],
        &[&words],
        tier,
        &seed,
    )
    .ok_or(Pool5PayWordError::VerificationFailed)?;
    if proof.statements_root != p.statements_root() {
        return Err(Pool5PayWordError::VerificationFailed);
    }
    Ok((p, proof))
}
